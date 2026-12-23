module
public import StripValue

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {i j r s : ℕ} {u v w : Rail}

theorem extendPairs {p : ℕ → ℕ} (d : i < j) (b : j < k+6)
    (ij : Set.InjOn p ↑(range (k+4)))
    (ok : ∀ s < k+4, s ≤ p s ∧ p s ≤ s+2 ∧ p s ≠ i ∧ p s ≠ j) :
    PM (strip k) (stripX k)
      (insert {posV i,posV j} (railPairs (range (k+4)) p)) ∨ 3 < j-i := by
  by_cases l : 3 < j-i
  · exact .inr l
  left
  let D := range (k+4)
  have a (s) (q : s ∈ D) : adj (strip k) (negV s) (posV (p s)) :=
    bandNP (mem_range.mp q) (ok _ (mem_range.mp q)).1 (ok _ (mem_range.mp q)).2.1
  have eq : D.image negV ∪ D.image (posV ∘ p) = stripX k \ {posV i,posV j} := by
    apply eq_of_subset_of_card_le
    · intro x t
      rcases mem_union.mp t with r|r
      · obtain ⟨s,q,rfl⟩ := mem_image.mp r
        simp [stripX,show s < k+4 from mem_range.mp q]
      obtain ⟨s,q,rfl⟩ := mem_image.mp r
      have := mem_range.mp q
      have := ok _ (mem_range.mp q)
      simp [stripX]; omega
    have ds : Disjoint (D.image negV) (D.image (posV ∘ p)) := by
      apply disjoint_left.mpr
      rintro x a t
      obtain ⟨s,_,rfl⟩ := mem_image.mp a
      simp at t
    have sub : ({posV i,posV j} : Finset Rail) ⊆ stripX k := by
      simp [insert_subset_iff,stripX]; omega
    rw [card_union_of_disjoint ds,card_image_of_injective _ negInj,
      card_image_iff.mpr (posInj.comp_injOn ij),card_sdiff_of_subset sub,stripOrder,
      card_pair (fun p => d.ne (posInj p)),show D.card = k+4 from card_range _]
    omega
  have r := railMatching a ij
  rw [eq] at r
  exact pmInsert (bandPP (by omega) b (by omega) (by omega) d.ne) (posBand.mpr (by omega))
    (posBand.mpr b) r

theorem stepPM (d : i < j) (b : j < k+6) (l : j ≤ i+3) :
    PM (strip k) (stripX k)
      (insert {posV i,posV j} (railPairs (range (k+4)) (bypass i j))) := by
  refine (extendPairs d b ?_ ?_).resolve_right (by omega)
  · intro x _ y _ e
    unfold bypass at e
    split_ifs at e <;> omega
  intro s _
  unfold bypass
  split_ifs <;> omega

theorem bridgePM (a : i+1 < k+4) :
    PM (strip k) (stripX k)
      (insert {posV i,posV (i+3)} (railPairs (range (k+4))
        (bypass i (i+3) ∘ Equiv.swap i (i+1)))) := by
  refine (extendPairs (by omega) (by omega) ?_ ?_).resolve_right (by omega)
  · intro x _ y _ e
    apply (Equiv.swap i (i+1)).injective
    simp only [Function.comp_apply,bypass] at e
    split_ifs at e <;> omega
  intro s _
  simp only [Function.comp_apply]
  by_cases d : s = i
  · subst s; rw [Equiv.swap_apply_left]; unfold bypass; split_ifs <;> omega
  by_cases b : s = i+1
  · subst s; rw [Equiv.swap_apply_right]; unfold bypass; split_ifs <;> omega
  rw [Equiv.swap_apply_of_ne_of_ne d b]
  unfold bypass
  split_ifs <;> omega

theorem sameSide {S : Finset Rail} {p : ℕ → ℕ} (t : Tight (strip k) (stripX k) S)
    (m : PM (strip k) (stripX k)
      (insert {posV i,posV j} (railPairs (range (k+4)) p))) (n : i ≠ j)
    (a : r < k+4) (b : ¬(posV i ∈ S ↔ posV j ∈ S)) :
    negV r ∈ S ↔ posV (p r) ∈ S := by
  by_contra bad
  have d : posV i ≠ posV j := fun e => n (posInj e)
  have e := (pairCross d (S := S)).mpr (by tauto)
  have f := (pairCross (negPos r (p r)) (S := S)).mpr (by tauto)
  have h := card_le_one.mp (t _ m).le _ (mem_filter.mpr ⟨mem_insert_self _ _,e⟩)
    _ (mem_filter.mpr ⟨mem_insert_of_mem (mem_image.mpr ⟨r,mem_range.mpr a,rfl⟩),f⟩)
  have : negV r ∈ ({posV i,posV j} : Finset Rail) := h.symm ▸ mem_insert_self _ _
  simp at this

def agrees (S : Finset Rail) (u v : Rail) := (u ∈ S ↔ v ∈ S)

theorem majorityWindow {S : Finset Rail} (t : Tight (strip k) (stripX k) S) (a : i < k+4) :
    (¬agrees S (posV i) (posV (i+1)) → agrees S (negV i) (posV (i+2))) ∧
    (¬agrees S (posV i) (posV (i+2)) → agrees S (negV i) (posV (i+1))) ∧
    (¬agrees S (posV (i+1)) (posV (i+2)) → agrees S (negV i) (posV i)) := by
  refine ⟨?_,?_,?_⟩
  · intro n
    have h := sameSide t (stepPM (by omega) (by omega) (by omega)) (by omega) a
      (show ¬(posV i ∈ S ↔ posV (i+1) ∈ S) from n)
    simpa [bypass,agrees] using h
  · intro n
    have h := sameSide t (stepPM (by omega) (by omega) (by omega)) (by omega) a
      (show ¬(posV i ∈ S ↔ posV (i+2) ∈ S) from n)
    simpa [bypass,agrees] using h
  intro n
  have h := sameSide t (stepPM (by omega) (by omega) (by omega)) (by omega) a
    (show ¬(posV (i+1) ∈ S ↔ posV (i+2) ∈ S) from n)
  simpa [bypass,agrees] using h

theorem bridgeSide {S : Finset Rail} (t : Tight (strip k) (stripX k) S) (a : i+1 < k+4) :
    agrees S (posV i) (posV (i+3)) ∨ agrees S (posV (i+1)) (posV (i+2)) := by
  by_cases n : agrees S (posV i) (posV (i+3))
  · exact .inl n
  have b : ¬(posV i ∈ S ↔ posV (i+3) ∈ S) := n
  have l : i < k+4 := by omega
  have h := sameSide t (stepPM (by omega) (by omega) (by omega)) (by omega) l b
  have r := sameSide t (bridgePM a) (by omega) l b
  simp [bypass] at h r
  exact .inr (h.symm.trans r)

end C3
