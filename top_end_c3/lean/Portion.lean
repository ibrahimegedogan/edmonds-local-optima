module
public import BranchBill

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {w zt : Finset V → ℚ} {pot : V → ℚ} {r : ℚ}
  {s t : Finset V → ℚ}

variable {C : Edges V}

def branchUnion (L : Edges V) (X : Finset V) (C : Edges V) := C.biUnion (branchCuts L X)
def removed (M C : Edges V) := C.biUnion (inside M)
def saving (M : Edges V) (zt : Finset V → ℚ) (S : Finset V) := zt S - toll M zt S

theorem branchDisjoint (l : Reduced X L a) (av : a ∈ X) (d : Dual G X L w pot zt) (sep : Disjoint U T)
    (outside : x ∈ X \ (U ∪ T)) : Disjoint (branchCuts L X U) (branchCuts L X T) := by
  apply disjoint_left.mpr
  intro S i j
  obtain ⟨p,b⟩ := mem_filter.mp i
  have a := (mem_filter.mp j).2
  obtain ⟨s,o,_⟩ := d.1 S p
  obtain ⟨y,v⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨z,n⟩ := mem_sdiff.mp outside
  rcases b with q|q <;> rcases a with r|r
  · exact disjoint_left.mp sep (q v) (r v)
  · by_cases t : x ∈ S
    · exact n (mem_union_left _ (q t))
    exact n (mem_union_right _ (r (mem_sdiff.mpr ⟨z,t⟩)))
  · by_cases t : x ∈ S
    · exact n (mem_union_right _ (r t))
    exact n (mem_union_left _ (q (mem_sdiff.mpr ⟨z,t⟩)))
  have k := mem_sdiff.mpr ⟨av,(l.2 S p).1⟩
  exact disjoint_left.mp sep (q k) (r k)

theorem singleRemoval (d : Dual G X L (pmVec M) pot zt) (u : U ⊆ X) (rim : AtRim L X U zt t)
    (low : IsLow L pot zt h X t) (f : PM G X F) (one : (boundary F U).card = 1)
    (m : Match G M) (v : verts M ⊆ X) :
    (∑ S ∈ branchCuts L X U, saving M zt S) - (∑ e ∈ inside M U, net L pot zt e) -
      (∑ x ∈ U \ verts M, pot x) ≤ (h : ℚ) + (boundary M U).card * (h : ℚ) := by
  have a := (abs_le.mp (branchBill d u rim low m v)).2
  have b := branchLower d u rim low f one
  have c := sum_sdiff (f := pot) (inter_subset_right : verts M ∩ U ⊆ U)
  rw [show U \ (verts M ∩ U) = U \ verts M by ext; simp] at c
  unfold saving
  rw [sum_sub_distrib]
  linarith

theorem insideSeparated (m : Match G M) (d : Disjoint S T) :
    Disjoint (inside M S) (inside M T) := by
  apply disjoint_left.mpr
  intro e i j
  obtain ⟨x,v⟩ := card_pos.mp (show 0 < e.card by rw [m.two _ (mem_filter.mp i).1]; decide)
  exact disjoint_left.mp d ((mem_filter.mp i).2 v) ((mem_filter.mp j).2 v)

theorem removeBound (l : Reduced X L a) (i : a ∈ X) (d : Dual G X L (pmVec M) pot zt)
    (m : Match G M) (v : verts M ⊆ X) (f : PM G X F)
    (atU : ∀ U ∈ C, U ⊆ X ∧ (boundary F U).card = 1 ∧
      ∃ t, AtRim L X U zt t ∧ IsLow L pot zt h X t)
    (dis : ∀ S ∈ C, ∀ T ∈ C, S ≠ T → Disjoint S T) (p : x ∈ X \ verts C)
    (cnt : C.card ≤ 4) (ex : (∑ U ∈ C, (boundary M U).card) ≤ 2*B₀ h) :
    (∑ S ∈ branchUnion L X C, saving M zt S) - (∑ e ∈ removed M C, net L pot zt e) -
      (∑ y ∈ verts C \ verts M, pot y) ≤ 4*(h : ℚ) + 2*B₀ h*h := by
  have da : (↑C : Set (Finset V)).PairwiseDisjoint (branchCuts L X) := by
    intro U j T k n
    refine branchDisjoint l i d (dis U j T k n) (x := x) ?_
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp p).1,fun r => (mem_sdiff.mp p).2
      ((mem_union.mp r).elim (fun b => memV.mpr ⟨_,j,b⟩) (fun b => memV.mpr ⟨_,k,b⟩))⟩
  have db : (↑C : Set (Finset V)).PairwiseDisjoint (inside M) :=
    fun _ j _ k n => insideSeparated m (dis _ j _ k n)
  have dc : (↑C : Set (Finset V)).PairwiseDisjoint (fun U => U \ verts M) :=
    fun _ j _ k n => (dis _ j _ k n).mono sdiff_subset sdiff_subset
  have eq : verts C \ verts M = C.biUnion (fun U => U \ verts M) := by
    ext; simp only [memV,mem_sdiff,mem_biUnion]; grind
  rw [branchUnion,removed,eq,sum_biUnion da,sum_biUnion db,sum_biUnion dc,
    ← sum_sub_distrib,← sum_sub_distrib]
  have est : (∑ U ∈ C, ((h : ℚ) + (boundary M U).card * (h : ℚ))) ≤ 4*(h : ℚ) + 2*B₀ h*h := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,← Nat.cast_sum]
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) (by positivity))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ex) (by positivity))
  apply le_trans _ est
  apply sum_le_sum
  intro U j
  obtain ⟨u,o,t,r,b⟩ := atU _ j
  exact singleRemoval d u r b f o m v

theorem clipIdentity (m : Match G M) (v : verts M ⊆ X) (L : Edges V)
    (pot : V → ℚ) (zt : Finset V → ℚ) :
    (∑ e ∈ M, net L pot zt e) + (∑ x ∈ X \ verts M, pot x) =
      tau X L pot zt + ∑ S ∈ L, saving M zt S := by
  unfold net tau saving toll
  rw [sum_sub_distrib,verticesSum m,totalLoad,sum_sub_distrib]
  linarith [sum_sdiff (f := pot) v]

end C3
