module
public import PolytopeDual

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z : V} {h k n : ℕ}


variable {L : Edges V} {w t : Finset V → ℚ}

abbrev PMRow (G : Edges V) (X : Finset V) (L : Edges V) :=
  X ⊕ X ⊕ L ⊕ G

def rhsPM (G : Edges V) (X : Finset V) (L : Edges V) : PMRow G X L → ℚ
  | .inl _ => 1
  | .inr (.inl _) => -1
  | .inr (.inr (.inl _)) => -1
  | .inr (.inr (.inr _)) => 0

def colPM (G : Edges V) (X : Finset V) (L : Edges V) (e : Finset V) : PMRow G X L → ℚ
  | .inl i => if i.val ∈ e then -1 else 0
  | .inr (.inl i) => if i.val ∈ e then 1 else 0
  | .inr (.inr (.inl S)) => if crosses S.val e then 1 else 0
  | .inr (.inr (.inr f)) => if e = f.val then 1 else 0

def Fractional (G : Edges V) (X : Finset V) (L : Edges V) (t : Finset V → ℚ) :=
  (∀ e ∈ G, 0 ≤ t e) ∧
  (∀ x ∈ X, (∑ e ∈ G, if x ∈ e then t e else 0) = 1) ∧
  (∀ S ∈ L, 1 ≤ ∑ e ∈ boundary G S, t e)

theorem pmFeasible :
    feasible G (colPM G X L) (rhsPM G X L) t ↔ Fractional G X L t := by
  have a (x : X) :
      ∑ e ∈ G, t e * colPM G X L e (.inl x) =
      -(∑ e ∈ G, if x.val ∈ e then t e else 0) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun e _ => by simp [colPM]; split <;> simp
  have b (x : X) :
      ∑ e ∈ G, t e * colPM G X L e (.inr (.inl x)) =
      ∑ e ∈ G, if x.val ∈ e then t e else 0 := by simp [colPM]
  have c (S : L) :
      ∑ e ∈ G, t e * colPM G X L e (.inr (.inr (.inl S))) =
      ∑ e ∈ boundary G S.val, t e := by simp [colPM,boundary,sum_filter]
  have d (f : G) :
      ∑ e ∈ G, t e * colPM G X L e (.inr (.inr (.inr f))) = t f.val := by
    simp [colPM,f.2]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro e i
      have q := h (.inr (.inr (.inr ⟨e,i⟩)))
      rw [d,rhsPM,zero_add] at q
      exact q
    · intro x i
      have p := h (.inl ⟨x,i⟩)
      have q := h (.inr (.inl ⟨x,i⟩))
      rw [a,rhsPM] at p
      rw [b,rhsPM] at q
      exact le_antisymm (by linarith) (by linarith)
    intro S i
    have p := h (.inr (.inr (.inl ⟨S,i⟩)))
    rw [c,rhsPM] at p
    linarith
  rintro ⟨n,y,z⟩ (x|x|S|f)
  · rw [a,rhsPM,y _ x.2]; simp
  · rw [b,rhsPM,y _ x.2]; simp
  · rw [c,rhsPM]
    linarith [z _ S.2]
  rw [d,rhsPM,zero_add]; exact n _ f.2

def pmVec (M : Edges V) (e : Finset V) : ℚ := if e ∈ M then 1 else 0

theorem vecPM (p : PM G X M) (odd : ∀ S ∈ L, S ⊆ X ∧ S.card % 2 = 1) :
    Fractional G X L (pmVec M) := by
  refine ⟨fun e _ => by unfold pmVec; split <;> simp,?_,?_⟩
  · intro x i
    obtain ⟨f,u,v⟩ := memV.mp (p.2.symm ▸ i : x ∈ verts M)
    rw [sum_eq_single_of_mem f (p.1.sub u)]
    · simp [v,pmVec,u]
    intro e _ d
    by_cases j : x ∈ e
    · have k : e ∉ M := fun h => d (p.1.uniq h u j v)
      simp [j,pmVec,k]
    simp [j]
  intro S i
  have h := oddBoundary p (odd _ i).1 (odd _ i).2
  obtain ⟨e,k⟩ := card_pos.mp (by omega : 0 < (boundary M S).card)
  have b := filter_subset_filter (crosses S) p.1.sub k
  have a : pmVec M e = 1 := by simp [pmVec,(mem_filter.mp k).1]
  rw [← a]
  exact single_le_sum (fun f _ => by unfold pmVec; split <;> simp) b

def liftFin {I : Type} (s : Finset I) (u : s → ℚ) (i : I) :=
  if h : i ∈ s then u ⟨i,h⟩ else 0

theorem liftSum {I : Type} (s : Finset I) (u : s → ℚ) :
    ∑ i : s, u i = ∑ i ∈ s, liftFin s u i := by
  rw [sum_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro i _
  simp [liftFin]

def pmY (u : PMRow G X L → ℚ) (i : V) :=
  liftFin X (fun x => u (.inl x) - u (.inr (.inl x))) i

def pmZ (u : PMRow G X L → ℚ) (S : Finset V) :=
  liftFin L (fun T => u (.inr (.inr (.inl T)))) S

theorem matchingObjective (u : PMRow G X L → ℚ) :
    lin u (rhsPM G X L) = tau X L (pmY u) (pmZ u) := by
  unfold lin tau pmY pmZ
  rw [← liftSum,← liftSum]
  simp only [Fintype.sum_sum_type,rhsPM,mul_one,mul_neg,mul_zero,sum_neg_distrib,
    sum_const_zero,sum_sub_distrib]
  ring


theorem matchingColumn (u : PMRow G X L → ℚ) (n : ∀ i, 0 ≤ u i)
    (sub : e ⊆ X) :
    -(∑ x ∈ e, pmY u x) + loadCut L (pmZ u) e ≤ lin u (colPM G X L e) := by
  have a : (∑ x ∈ e, pmY u x) =
      ∑ i : X, if i.val ∈ e then u (.inl i) - u (.inr (.inl i)) else 0 := by
    have h : (∑ x ∈ e, pmY u x) = ∑ x ∈ X, if x ∈ e then pmY u x else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
    rw [h,sum_subtype X (p := (· ∈ X)) (fun _ => Iff.rfl)]
    apply sum_congr rfl
    intro i _
    simp [pmY,liftFin]
  have b : loadCut L (pmZ u) e =
      ∑ S : L, if crosses S.val e then u (.inr (.inr (.inl S))) else 0 := by
    unfold loadCut
    rw [sum_subtype L (p := (· ∈ L)) (fun _ => Iff.rfl)]
    apply sum_congr rfl
    intro i _
    simp [pmZ,liftFin]
  rw [a,b]
  unfold lin
  simp only [Fintype.sum_sum_type,colPM,mul_ite,mul_neg,mul_one,mul_zero]
  have p : 0 ≤ ∑ i : G, if e = i.val then u (.inr (.inr (.inr i))) else 0 := by
    apply sum_nonneg
    intro i _
    split
    · apply n
    exact le_rfl
  have eq : -(∑ i : X, if i.val ∈ e then u (.inl i) - u (.inr (.inl i)) else 0) =
      (∑ i : X, if i.val ∈ e then -u (.inl i) else 0) +
        ∑ i : X, if i.val ∈ e then u (.inr (.inl i)) else 0 := by
    rw [← sum_neg_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by split <;> ring
  rw [eq]
  linarith

theorem matchingDuality (p : HasPM G X) (all : verts G ⊆ X)
    (odd : ∀ S ∈ L, S ⊆ X ∧ S.card % 2 = 1)
    (nn : ∀ e ∈ G, 0 ≤ w e) {B : ℚ}
    (bound : ∀ t, Fractional G X L t → valLP G w t ≤ B) :
    ∃ y z t, Dual G X L w y z ∧ Fractional G X L t ∧
      valLP G w t = tau X L y z ∧ tau X L y z ≤ B := by
  obtain ⟨M,m⟩ := p
  obtain ⟨t,u,f,n,k,h⟩ := rationalDuality G (colPM G X L) (rhsPM G X L) w
    ⟨_,pmFeasible.mpr (vecPM m odd)⟩ ⟨B,fun t l => bound t (pmFeasible.mp l)⟩
  rw [matchingObjective] at h
  refine ⟨pmY u,pmZ u,t,⟨?_,?_⟩,pmFeasible.mp f,h,h ▸ bound t (pmFeasible.mp f)⟩
  · intro S i
    exact ⟨(odd _ i).1,(odd _ i).2,by unfold pmZ liftFin; rw [dite_eq_left i]; apply n⟩
  intro e i
  have sub : e ⊆ X := fun _ j => all (memV.mpr ⟨_,i,j⟩)
  refine ⟨nn _ i,?_⟩
  unfold slack
  linarith [matchingColumn u n sub,k _ i]

end General
