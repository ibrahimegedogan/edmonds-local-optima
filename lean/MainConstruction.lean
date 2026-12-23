module
public import Witness

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
variable {L R : Type} [Fintype L] [Fintype R]
variable {G : Graph L R} {M N : Edges L R} {j k d : ℕ}

namespace Main
open Layers
variable {h p s : ℕ} {A : Board h}
abbrev Low (h s : ℕ) := Fin h ⊕ Fin (s-1)
def t (h s : ℕ) := h+s-1
def q (p s : ℕ) := p+s-1
abbrev Ordinary (h s : ℕ) := Low h s ⊕ Fin (t h s+s+1)
abbrev Rows (h k s : ℕ) := Row (Ordinary h s) (k-3) s
abbrev Columns (h k s : ℕ) := Col (Ordinary h s) (k-3) s

def padded (A : Board h) (s : ℕ) : Graph (Low h s) (Low h s)
  | .inl i,.inl j => A i j
  | _,_ => True
def pad (s : ℕ) (I : Finset (Fin h)) := I.disjSum (univ : Finset (Fin (s-1)))

theorem pad_witness (hs : 2 ≤ s) {I J : Finset (Fin h)}
    (a : I.card = p) (b : J.card = p) (e : ∀ i ∈ I, ∀ j ∈ J, A i j) :
    (pad s I).card = q p s ∧ (pad s J).card = q p s ∧
      ∀ i ∈ pad s I, ∀ j ∈ pad s J, padded A s i j := by
  refine ⟨by simp [pad,a,q];omega,by simp [pad,b,q];omega,?_⟩
  rintro (i|i) u (j|j) v <;> simp [pad,padded] at u v ⊢
  exact e i u j v

theorem padding (A : Board h) (p : ℕ) (hs : 2 ≤ s) :
    Square (padded A s) (q p s) ↔ Square A p := by
  constructor
  · rintro ⟨I,J,a,b,e⟩
    have l (Z : Finset (Low h s)) (c : Z.card = q p s) : p ≤ (lefts Z).card := by
      have v := card_le_univ (rights Z)
      rw [Fintype.card_fin] at v
      rw [split_card] at c
      unfold q at c
      omega
    obtain ⟨X,x,c⟩ := exists_subset_card_eq (l I a)
    obtain ⟨Y,y,f⟩ := exists_subset_card_eq (l J b)
    exact ⟨X,Y,c,f,fun i u j v => e _ (in_lefts.mp (x u)) _ (in_lefts.mp (y v))⟩
  · rintro ⟨I,J,a,b,e⟩
    exact ⟨_,_,pad_witness hs a b e⟩

def low (h s : ℕ) : Finset (Ordinary h s) := embedL _ univ
def chosen (h p s : ℕ) : Finset (Ordinary h s) := embedR _ (first _ (q p s))
def deleted (A : Board h) (s : ℕ) : Graph (Ordinary h s) (Ordinary h s)
  | .inl i,.inl j => padded A s i j
  | _,_ => False

theorem low_size (h : ℕ) (hs : 2 ≤ s) : (low h s).card = t h s := by
  rw [low,el_size,card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin];unfold t;omega
theorem chosen_size (b : p ≤ h) (s : ℕ) : (chosen h p s).card = q p s := by
  rw [chosen,er_size,first_card]; unfold t q;omega

def frame (A : Board h) (hp : 1 ≤ p) (ph : p ≤ h) (hs : 2 ≤ s) :
    Frame (Ordinary h s) s where
  low := low h s
  P := chosen h p s
  miss := deleted A s
  size := by rw [low_size h hs]; rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]; unfold t; omega
  apart := by apply disjoint_left.mpr; rintro (i|i) <;> simp [chosen,low]
  support := by rintro (i|i) (j|j) e <;> simp [deleted,low] at e ⊢
  enough := by rw [chosen_size ph]; unfold q; omega
  small := by rw [chosen_size ph,low_size h hs]; unfold t q;omega
  wide := hs

theorem holes (A : Board h) (hp : 1 ≤ p) (ph : p ≤ h) (hs : 2 ≤ s) :
    (frame A hp ph hs).contains ↔ Square A p := by
  let F := frame A hp ph hs
  have e : F.P.card = q p s := chosen_size ph s
  rw [← padding A p hs]
  constructor
  · rintro ⟨I,J,⟨x,y,a,b⟩,f⟩
    have l (Z : Finset (Ordinary h s)) (g : Z ⊆ F.low) : (lefts Z).card = Z.card :=
      restrict_left (fun i u => el_no (g u))
    refine ⟨lefts I,lefts J,(l _ x).trans (a.trans e),(l _ y).trans (b.trans e),?_⟩
    exact fun _ u _ v => f _ (in_lefts.mp u) _ (in_lefts.mp v)
  · rintro ⟨I,J,a,b,f⟩
    let high := Fin (t h s+s+1)
    refine ⟨embedL high I,embedL high J,⟨by rintro (i|i) z <;> simp [frame,low] at z ⊢,
      by rintro (i|i) z <;> simp [frame,low] at z ⊢,(el_size _ _).trans (a.trans e.symm),
      (el_size _ _).trans (b.trans e.symm)⟩,?_⟩
    rintro (i|i) u (j|j) v <;> simp only [el_mem,el_no] at u v
    exact f i u j v

def graph (A : Board h) (k : ℕ) (hp : 1 ≤ p) (ph : p ≤ h) (hs : 2 ≤ s) :
    Graph (Rows h k s) (Columns h k s) := (frame A hp ph hs).graph (k-3)

theorem order (h : ℕ) (hk : 3 ≤ k) (hs : 2 ≤ s) :
    Fintype.card (Rows h k s) = 2*h+k*s ∧ Fintype.card (Columns h k s) = 2*h+k*s := by
  have e : (k-3)*s+3*s = k*s := by rw [← Nat.add_mul,Nat.sub_add_cancel hk]
  rw [← show Fintype.card (Rows h k s) = Fintype.card (Columns h k s) from balanced _ _ _]
  rw [count_rows]
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  unfold t; omega

theorem expansion (A : Board h) (k : ℕ) (hp : 1 ≤ p) (ph : p ≤ h) (hs : 2 ≤ s) :
    let G := graph A k hp ph hs
    Surplus G (s-1) ∧ HasPerfect G ∧ ExtendsThrough G (s-1) :=
  ⟨(frame A hp ph hs).surplus _,(frame A hp ph hs).extendable _⟩

theorem main (A : Board h) (hp : 1 ≤ p) (ph : p ≤ h) (hk : 3 ≤ k) (hs : 2 ≤ s) :
    let G := graph A k hp ph hs
    ((¬ Square A p) → worst G = ↑k ∧ beta G k = 2*h+k*s) ∧
    (Square A p → worst G = ↑(k+1) ∧ beta G k = 2*h+k*s-1) ∧
    ((↑k : ℕ∞) < worst G ↔ Square A p) ∧
    (∀ M, Local G M k → M.card + 1 = 2*h+k*s ∨ M.card = 2*h+k*s) := by
  intro G
  let F := frame A hp ph hs
  have a := F.dichotomy (k-3)
  have b := F.hardness (k-3)
  have l := (order h hk hs).1
  have x : k-3+3 = k := Nat.sub_add_cancel hk
  have y : k-3+4=k+1 := by omega
  change Fintype.card (Row (Ordinary h s) (k-3) s) = _ at l
  rw [x,y,l] at a
  rw [x] at b
  have e : F.contains ↔ Square A p := holes A hp ph hs
  refine ⟨fun n => a.2 (mt e.mp n),?_,b.trans e,?_⟩
  · intro t
    obtain ⟨w,r⟩ := a.1 (e.mpr t)
    exact ⟨w, Nat.eq_sub_of_add_eq r⟩
  · intro M v
    have u : Local (F.graph (k-3)) M (k-3+3) := by rw [x]; exact v
    rw [← l]
    exact Frame.local_sizes u

theorem parameter_reduction (A : Board h) (hp : 1 ≤ p) (ph : p ≤ h) (hk : 3 ≤ k)
    (hs : 2 ≤ s) : beta (graph A k hp ph hs) k ≤ 2*h+k*s-1 ↔ Square A p := by
  have t := main A hp ph hk hs
  constructor
  · intro b
    by_contra n
    have := (t.1 n).2
    omega
  · exact fun a => (t.2.1 a).2.le

end Main
end Matching
