module
public import StripDual

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

theorem stripValue (k) :
    tau (stripX k) (gaps k) (stripPot k) (fun _ => 1) = 2 := by
  have d : Disjoint ((range (k+4)).image negV) ((range (k+4+2)).image posV) := by
    apply disjoint_left.mpr
    rintro x a t
    obtain ⟨j,_,rfl⟩ := mem_image.mp a
    simp at t
  have a : (∑ i ∈ range (k+4), stripPot k (negV i)) = (k+4 : ℚ)*(-1/2) := by
    simp [stripPot,twiceY,negV]
  have b : (∑ i ∈ range (k+4+2), stripPot k (posV i)) = 1+(k+2 : ℚ)*(3/2)+1 := by
    rw [show k+4+2 = 2+(k+2)+2 by omega,sum_range_add,sum_range_add]
    have mid : (∑ i ∈ range (k+2), stripPot k (posV (2+i))) = (k+2 : ℚ)*(3/2) := by
      have t (i) (j : i ∈ range (k+2)) : stripPot k (posV (2+i)) = 3/2 := by
        have := mem_range.mp j
        simp [stripPot,twiceY,posV,show 2+i ≤ k+3 by omega]
      rw [sum_congr rfl t,sum_const,card_range,nsmul_eq_mul]
      push_cast
      rfl
    rw [mid]
    norm_num [sum_range_succ,stripPot,twiceY,posV,show ¬2+(k+2) ≤ k+3 by omega,
      show ¬2+(k+2)+1 ≤ k+3 by omega]
  rw [tau,stripX,bands,sum_union d,sum_image negInj.injOn,sum_image posInj.injOn,a,b,gaps,
    sum_const,card_image_of_injective _ gapInj,card_range,nsmul_eq_mul]
  push_cast
  ring

theorem stripScore (k) :
    Score (strip k) (stripX k) (stripW k) 2 ∧
    PM (strip k) (stripX k) (stripF k) ∧ (stripF k ∩ stripW k).card = 2 := by
  have upper : Score (strip k) (stripX k) (stripW k) 2 := by
    intro M m
    have q := pmWeakDual m (stripDual k)
    rw [weightCount,stripValue] at q
    exact_mod_cast q
  exact ⟨upper,stripFull _,le_antisymm (upper _ (stripFull k)) (stripAttains k)⟩

end C3
