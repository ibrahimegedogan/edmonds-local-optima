module
public import StripBrick

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {i j r s : ℕ} {u v w : Rail}

def stripW (k : ℕ) : Edges Rail :=
  insert {posV 0,posV 1} (insert {posV (k+4),posV (k+5)}
    (railPairs ((range (k+3)).erase 0) (fun i => i+1)))

theorem stripNear (k) :
    PM (strip k) (stripX k \ {negV 0,negV (k+3)}) (stripW k) := by
  let D := (range (k+3)).erase 0
  have a (i) (h : i ∈ D) : adj (strip k) (negV i) (posV (i+1)) := by
    have := mem_erase.mp h
    have := mem_range.mp this.2
    exact bandNP (by omega) (by omega) (by omega)
  have m := railMatching a (fun _ _ _ _ t => Nat.add_right_cancel t)
  have eq : D.image negV ∪ D.image (posV ∘ (fun i => i+1)) =
      ((stripX k \ {negV 0,negV (k+3)}) \ {posV 0,posV 1}) \ {posV (k+4),posV (k+5)} := by
    ext x
    obtain ⟨i,b⟩ := x
    cases b
    · change negV i ∈ _ ↔ negV i ∈ _
      simp [stripX,D]
      omega
    change posV i ∈ _ ↔ posV i ∈ _
    simp [stripX,D]
    constructor
    · rintro ⟨j,⟨_,_⟩,_⟩
      omega
    intro h
    exact ⟨i-1,by omega,by omega⟩
  rw [eq] at m
  unfold stripW
  apply pmInsert (bandPP (by omega) (by omega) (by omega) (by omega) (by decide))
    (by simp [stripX]) (by simp [stripX])
  exact pmInsert (bandPP (by omega) (by omega) (by omega) (by omega) (by omega))
    (by simp [stripX]) (by simp [stripX]) m


def frontShift (i : ℕ) := (Equiv.swap 0 1 i) + 2
def stripF (k : ℕ) : Edges Rail :=
  insert {posV 0,posV 1} (railPairs (range (k+4)) frontShift)

theorem stripFull (k) : PM (strip k) (stripX k) (stripF k) := by
  let D := range (k+4)
  have a (i) (h : i ∈ D) : adj (strip k) (negV i) (posV (frontShift i)) := by
    have t := mem_range.mp h
    by_cases z : i = 0
    · subst i
      rw [frontShift,Equiv.swap_apply_left]
      apply stripAdj (negBand.mpr t) (posBand.mpr (by omega)) (negPos _ _)
      simp [stripLink,location,twiceY,posV,negV]
    by_cases n : i = 1
    · subst i
      rw [frontShift,Equiv.swap_apply_right]
      exact bandNP t (by decide) (by decide)
    rw [frontShift,Equiv.swap_apply_of_ne_of_ne z n]
    exact bandNP t (by omega) le_rfl
  have m := railMatching a (fun _ _ _ _ t => (Equiv.swap (0 : ℕ) 1).injective (Nat.add_right_cancel t))
  have eq : D.image negV ∪ D.image (posV ∘ frontShift) = stripX k \ {posV 0,posV 1} := by
    ext x
    obtain ⟨i,b⟩ := x
    cases b
    · change negV i ∈ _ ↔ negV i ∈ _
      simp [D,stripX]
    change posV i ∈ _ ↔ posV i ∈ _
    simp [D,stripX,frontShift]
    constructor
    · rintro ⟨j,u,r⟩
      by_cases z : j = 0
      · subst j; rw [Equiv.swap_apply_left] at r; omega
      by_cases n : j = 1
      · subst j; rw [Equiv.swap_apply_right] at r; omega
      rw [Equiv.swap_apply_of_ne_of_ne z n] at r
      omega
    intro h
    by_cases z : i = 2
    · exact ⟨1,by omega,by rw [Equiv.swap_apply_right]; omega⟩
    by_cases n : i = 3
    · exact ⟨0,by omega,by rw [Equiv.swap_apply_left]; omega⟩
    exact ⟨i-2,by omega,by rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]; omega⟩
  rw [eq] at m
  exact pmInsert (bandPP (by omega) (by omega) (by omega) (by omega) (by decide))
    (by simp [stripX]) (by simp [stripX]) m

theorem stripAttains (k) : 2 ≤ (stripF k ∩ stripW k).card := by
  let e : Finset Rail := {posV 0,posV 1}
  let f : Finset Rail := {negV 1,posV 2}
  have ne : e ≠ f := by
    intro h
    have i : negV 1 ∈ e := h.symm ▸ (show negV 1 ∈ f by simp [f])
    simp [e] at i
  rw [← card_pair ne]
  apply card_le_card
  apply insert_subset_iff.mpr
  refine ⟨by simp [e,stripW,stripF],singleton_subset_iff.mpr (mem_inter.mpr ⟨?_,?_⟩)⟩
  · exact mem_insert_of_mem (mem_image.mpr ⟨1,mem_range.mpr (by omega),
      by simp [f,frontShift]⟩)
  exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨1,mem_erase.mpr ⟨by decide,mem_range.mpr (by omega)⟩,rfl⟩))

end C3
