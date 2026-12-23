module
public import Layers

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
namespace Wall

structure Data where
  h : ℕ
  p : ℕ
  e : ℕ
  pos : 1 ≤ p
  fit : p ≤ h
  A : Board h

namespace Data
variable (a : Data)
def b := a.e+1
def w := a.h+1
def s := (a.h*a.w+a.h)*a.b
def t := (a.p*a.w+(a.h-a.p))*a.b
def z := (a.h-a.p)*a.w+a.p

theorem widths : a.s = a.t + a.z*a.b := by
  unfold s t z
  rw [← Nat.add_mul]
  have h := a.fit
  have q := Nat.add_mul (a.h-a.p) a.p a.w
  rw [Nat.sub_add_cancel h] at q
  congr 1
  omega

theorem wide : a.e < a.t ∧ a.e < a.s-a.t ∧ a.e+1 < a.s := by
  have u := a.pos
  have v := a.fit
  have f := Nat.mul_le_mul_right a.w u
  rw [Nat.one_mul] at f
  have p : 1 ≤ a.p*a.w+(a.h-a.p) := by have : a.w = a.h+1 := rfl; omega
  have q : 1 ≤ a.z := by unfold z; omega
  have j := Nat.mul_le_mul_right a.b p
  have l := Nat.mul_le_mul_right a.b q
  rw [Nat.one_mul] at j l
  change a.b ≤ a.t at j
  have := a.widths
  have : a.b = a.e+1 := rfl
  omega

abbrev U := Fin a.h × Fin (a.w*a.b)
abbrev Z := Fin a.h × Fin a.b
abbrev Base := a.U ⊕ a.Z
abbrev V := a.Base ⊕ (Fin (a.s-a.t) ⊕ Fin (a.t+a.e))
def D : Finset a.V := embedR a.Base (embedL _ univ)
def H : Finset a.V := embedR a.Base (embedR _ univ)

theorem baseSize : Fintype.card a.Base = a.s := by
  simp [Base,U,Z,s,Nat.add_mul,Nat.mul_assoc]
theorem size : Fintype.card a.V = 2*a.s+a.e := by
  have := a.widths
  unfold V
  rw [Fintype.card_sum,a.baseSize,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega
theorem dSize : a.D.card = a.s-a.t := by simp [D]
theorem hSize : a.H.card = a.t+a.e := by simp [H]
theorem apart : Disjoint a.D a.H := by
  apply disjoint_left.mpr
  rintro (i|i|i) <;> simp [D,H]

def F : Graph a.V a.V
  | .inr (.inr _), _ => True
  | _, .inr (.inl _) => True
  | .inl (.inl i), .inl (.inl j) => i.1 = j.1
  | .inl (.inr i), .inl (.inr j) => i.1 = j.1
  | .inl (.inl i), .inl (.inr j) => ¬ a.A i.1 j.1
  | _, _ => False

theorem diag (v : a.V) : a.F v v := by
  rcases v with ((i|j)|z|z) <;> simp [F]
theorem toD (v : a.V) {u : a.V} (h : u ∈ a.D) : a.F v u := by
  rcases u with (i|j|j) <;> simp [D] at h
  rcases v with (i|i|i) <;> simp [F]
theorem fromH {u : a.V} (h : u ∈ a.H) (v : a.V) : a.F u v := by
  rcases u with (i|j|j) <;> simp [H] at h
  trivial

def group (I K : Finset (Fin a.h)) : Finset a.V :=
  ((I ×ˢ univ).disjSum (K ×ˢ univ)).disjSum (embedL _ univ)

theorem groupSize (I K : Finset (Fin a.h)) :
    (a.group I K).card = (I.card*a.w+K.card)*a.b+(a.s-a.t) := by
  simp [group,Nat.add_mul,Nat.mul_assoc]

def selection (I J : Finset (Fin a.h)) := a.group I (univ \ J)
theorem selectionSize {I J : Finset (Fin a.h)} (i : I.card = a.p) (j : J.card = a.p) :
    (a.selection I J).card = a.s := by
  rw [selection,groupSize,i,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,j]
  change a.t + (a.s-a.t) = a.s
  have := a.widths
  omega

theorem shut {I J : Finset (Fin a.h)} (h : ∀ i ∈ I, ∀ j ∈ J, a.A i j) :
    neighbors a.F (a.selection I J) ⊆ a.selection I J := by
  intro v hv
  obtain ⟨u,hu,g⟩ := nb.mp hv
  rcases u with ((i|j)|z|z) <;> rcases v with ((r|c)|l|l) <;>
    simp [selection,group,F] at hu g ⊢
  · exact g ▸ hu
  · exact fun p => g (h _ hu _ p)
  · exact g ▸ hu

theorem digits {u v : ℕ} (bound : v ≤ a.h)
    (eq : u*a.w+v = a.p*a.w+(a.h-a.p)) : u = a.p ∧ v = a.h-a.p := by
  have w : a.w = a.h+1 := rfl
  rcases lt_trichotomy u a.p with l|r|l
  · have t := Nat.mul_le_mul_right a.w l
    rw [Nat.succ_mul] at t
    omega
  · subst u; omega
  · have t := Nat.mul_le_mul_right a.w l
    rw [Nat.succ_mul] at t
    omega

/-- The image is a union of whole groups even for an arbitrary input set. -/
theorem imageGroups {T : Finset a.V} (ne : T.Nonempty)
    (small : (neighbors a.F T).card ≤ a.s+a.e) :
    ∃ I K, neighbors a.F T = a.group I K := by
  have no (z : Fin (a.t+a.e)) (hz : Sum.inr (Sum.inr z) ∈ T) : False := by
    have all : neighbors a.F T = univ := eq_univ_of_forall fun v => nb.mpr ⟨_,hz,trivial⟩
    rw [all,card_univ,a.size] at small
    have := a.wide
    omega
  let I := univ.filter fun i : Fin a.h => ∃ r, Sum.inl (Sum.inl (i,r)) ∈ T
  let K := univ.filter fun j : Fin a.h =>
    (∃ r, Sum.inl (Sum.inr (j,r)) ∈ T) ∨ ∃ i ∈ I, ¬ a.A i j
  refine ⟨I,K,?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨u,hu,g⟩ := nb.mp hv
    rcases u with ((⟨i,r⟩|⟨j,r⟩)|z|z)
    · rcases v with ((⟨l,c⟩|⟨l,c⟩)|l|l) <;> simp [F,group] at g ⊢
      · subst l; exact mem_filter.mpr ⟨mem_univ _,r,hu⟩
      · exact mem_filter.mpr ⟨mem_univ _,Or.inr ⟨i,mem_filter.mpr ⟨mem_univ _,r,hu⟩,g⟩⟩
    · rcases v with ((⟨l,c⟩|⟨l,c⟩)|l|l) <;> simp [F,group] at g ⊢
      subst l; exact mem_filter.mpr ⟨mem_univ _,Or.inl ⟨r,hu⟩⟩
    · rcases v with ((i|j)|l|l) <;> simp [F,group] at g ⊢
    · exact (no z hu).elim
  · rcases v with ((⟨i,r⟩|⟨j,r⟩)|l|l) <;> simp [group,-nb]
    · intro h
      obtain ⟨z,hz⟩ := (mem_filter.mp h).2
      exact nb.mpr ⟨_,hz,rfl⟩
    · intro h
      rcases (mem_filter.mp h).2 with ⟨z,hz⟩|⟨i,hi,ni⟩
      · exact nb.mpr ⟨_,hz,rfl⟩
      obtain ⟨z,hz⟩ := (mem_filter.mp hi).2
      exact nb.mpr ⟨_,hz,ni⟩
    · obtain ⟨z,hz⟩ := ne
      exact nb.mpr ⟨_,hz,a.toD _ (by simp [D])⟩

theorem closure {T : Finset a.V} (c : T.card = a.s) :
    (neighbors a.F T).card ≤ a.s+a.e ↔
    ∃ I J : Finset (Fin a.h), I.card = a.p ∧ J.card = a.p ∧
      (∀ i ∈ I, ∀ j ∈ J, a.A i j) ∧ T = a.selection I J := by
  constructor
  · intro small
    have wide := a.wide
    have wt := a.widths
    obtain ⟨I,K,f⟩ := a.imageGroups (card_pos.mp (by omega)) small
    have sub : T ⊆ neighbors a.F T := fun i h => nb.mpr ⟨i,h,a.diag _⟩
    have l := card_le_card sub
    rw [f,a.groupSize] at small l
    have bound := card_le_univ K
    rw [Fintype.card_fin] at bound
    have eq : (I.card*a.w+K.card)*a.b = a.t := by
      have low : a.t ≤ (I.card*a.w+K.card)*a.b := by omega
      apply le_antisymm _ low
      by_contra! gt
      have p : a.p*a.w+(a.h-a.p) < I.card*a.w+K.card :=
        Nat.lt_of_mul_lt_mul_right gt
      have b := Nat.mul_le_mul_right a.b p
      rw [Nat.succ_mul] at b
      change a.t+a.b ≤ _ at b
      have : a.b = a.e+1 := rfl
      omega
    obtain ⟨i,k⟩ := a.digits bound (Nat.eq_of_mul_eq_mul_right
      (show 0 < a.b by unfold b; omega) eq)
    have closed := eq_of_subset_of_card_le sub (by rw [f,a.groupSize,eq]; omega)
    have tt := closed.trans f
    refine ⟨I,univ \ K,i,?_,?_,?_⟩
    · rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,k]
      have := a.fit
      omega
    · intro r hr j hj
      by_contra z
      let u : a.V := .inl (.inl (r,⟨0,Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩))
      let v : a.V := .inl (.inr (j,⟨0,Nat.succ_pos _⟩))
      have hv : v ∈ neighbors a.F T := nb.mpr ⟨u,by rw [tt]; simp [group,u,hr],z⟩
      rw [f] at hv
      exact (mem_sdiff.mp hj).2 (by simpa [group,v] using hv)
    · unfold selection
      rwa [Finset.sdiff_sdiff_eq_self (subset_univ K)]
  · rintro ⟨I,J,_,_,h,rfl⟩
    exact (card_le_card (a.shut h)).trans (by omega)

end Data
end Wall
end Matching
