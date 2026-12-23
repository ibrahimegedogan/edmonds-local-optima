module
public import Levels
public import TwinKernel

@[expose] public section
noncomputable section
open Classical Finset Matching
namespace TopBip
variable {L R : Type} {G : Graph L R} {M F P : Edges L R} {x : L} {y : R} {i k n : ℕ}

variable [Fintype L] [Fintype R]

def Forced (G : Graph L R) (e : L × R) :=
  ∀ F, Valid G F → F.card = nu G → e ∈ F

def layer (G : Graph L R) (M : Edges L R) (k i : ℕ) :=
  M.filter fun e => lev G M k e.1 = i+1

theorem closedCut (m : Local G M k) (f : Valid G F) (s : F.card = M.card+1) (lt : i < k)
    (a : (layer G M k i).card = 1) {x : L} (l : i < lev G M k x) :
    ∃ y, (x,y) ∈ F ∧ i < colLev G M k y := by
  have t := equation m f s lt
  unfold layer at a
  dsimp only at t
  have z : cross F (lev G M k) (colLev G M k) i = ∅ := card_eq_zero.mp (by omega)
  have w : x ∈ rows F := by
    by_contra h
    have ne : ((freeL F).filter fun u => i < lev G M k u).Nonempty :=
      ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,l⟩⟩
    have := card_pos.mpr ne
    omega
  obtain ⟨y,e⟩ := mem_rows.mp w
  refine ⟨_,e,lt_of_not_ge fun v => ?_⟩
  exact notMem_empty _ (z ▸ (show (x,y) ∈ cross F (lev G M k) (colLev G M k) i from
    mem_filter.mpr ⟨e,v,l⟩))

theorem forcedLevel (m : Local G M k) (s : M.card+1 = nu G) (lt : i+1 < k)
    (a : (layer G M k i).card = 1) (b : (layer G M k (i+1)).card = 1) :
    ∃ e, Forced G e ∧ lev G M k e.1 = i+1 := by
  obtain ⟨⟨x,y⟩,p⟩ := card_pos.mp (show 0 < (layer G M k i).card by omega)
  have l : lev G M k x = i+1 := (mem_filter.mp p).2
  obtain ⟨⟨u,z⟩,q⟩ := card_eq_one.mp b
  refine ⟨(x,z),?_,l⟩
  intro F f t
  obtain ⟨w,d,v⟩ := closedCut m f (t.trans s.symm) (by omega : i < k) a
    (show i < lev G M k x by omega)
  have up := downward m (f.edge d)
  have eq : colLev G M k w = i+1 := by omega
  have r : w ∈ cols M := by
    by_contra g
    rw [freeCol g] at eq
    omega
  obtain ⟨j,h⟩ := mem_cols.mp r
  have g := rise m.1 (by omega : 0 < k) h
  have e : (j,w) ∈ layer G M k (i+1) := mem_filter.mpr ⟨h,g.trans (congrArg (·+1) eq)⟩
  rw [q,mem_singleton] at e
  cases e
  exact d

theorem flexible (m : Local G M k) (s : M.card+1 = nu G) (f : Valid G F) (t : F.card = nu G) :
    (F.filter fun e => ¬ Forced G e).card ≤ 3*(nu G-(k+1))+2 := by
  let D := (range k).filter fun i => (layer G M k i).card ≠ 1
  have size : k+D.card ≤ M.card := by
    have di : (↑(range k) : Set ℕ).PairwiseDisjoint (layer G M k) := by
      intro i _ j _ ne
      apply disjoint_left.mpr
      intro e l r
      exact ne (Nat.succ.inj ((mem_filter.mp l).2.symm.trans (mem_filter.mp r).2))
    have sub : (range k).biUnion (layer G M k) ⊆ M := by
      intro e h
      obtain ⟨i,_,r⟩ := mem_biUnion.mp h
      exact (mem_filter.mp r).1
    have w := card_le_card sub
    rw [card_biUnion di] at w
    have low (i) (l : i ∈ range k) :
        1 + (if i ∈ D then 1 else 0) ≤ (layer G M k i).card := by
      have h := equation m f (t.trans s.symm) (mem_range.mp l)
      change _ = (layer G M k i).card at h
      split
      next q => have := (mem_filter.mp q).2; omega
      next => omega
    have h := (sum_le_sum low).trans w
    have eq : (range k).filter (· ∈ D) = D := filter_mem_eq_inter.trans
      (inter_eq_right.mpr (filter_subset _ _))
    rw [sum_add_distrib,← sum_filter,eq] at h
    simpa using h
  let bad := D ∪ D.image (fun i => i-1)
  have bound : bad.card ≤ 2*D.card := (card_union_le _ _).trans (by have := card_image_le (s := D) (f := fun i => i-1); omega)
  let good := range (k-1) \ bad
  have a : k-1 ≤ good.card + bad.card := by
    have z := card_sdiff_add_card_inter (range (k-1)) bad
    rw [card_range] at z
    exact z.symm.le.trans (Nat.add_le_add_left (card_le_card inter_subset_right) _)
  have w : good.card ≤ (F.filter (Forced G)).card := by
    apply card_le_card_of_surjOn (fun e => lev G M k e.1 - 1)
    intro i hi
    obtain ⟨d,u⟩ := mem_sdiff.mp hi
    have l := mem_range.mp d
    have clean (j : ℕ) (g : j = i ∨ j = i+1) : (layer G M k j).card = 1 := by
      by_contra z
      have y : j ∈ D := mem_filter.mpr ⟨mem_range.mpr (by omega),z⟩
      apply u
      rcases g with rfl|rfl
      · exact mem_union_left _ y
      exact mem_union_right _ (mem_image.mpr ⟨_,y,by omega⟩)
    obtain ⟨e,h,r⟩ := forcedLevel m s (by omega : i+1 < k)
      (clean _ (.inl rfl)) (clean _ (.inr rfl))
    exact ⟨e,mem_filter.mpr ⟨h _ f t,h⟩,by simp [r]⟩
  have z := card_filter_add_card_filter_not (s := F) (Forced G)
  omega

theorem forcedBound (m : Valid G M) (s : M.card+1 = nu G) (d : ell G M = ↑(k+1 : ℕ))
    (f : Valid G F) (t : F.card = nu G) :
    nu G - 3*(nu G-(k+1))-2 ≤ (F.filter (Forced G)).card := by
  have v : Local G M k := local_iff.mpr ⟨m,by rw [d]; exact_mod_cast Nat.lt_succ_self k⟩
  have := flexible v s f t
  have := card_filter_add_card_filter_not (s := F) (Forced G)
  omega

end TopBip
