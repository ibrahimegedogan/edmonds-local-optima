module
public import RectangleMatching

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {a p i j r s : ℕ} {A : Fin a → Fin a → Bool} {D E I J : Finset ℕ} {u v : Rail} {W : Edges Rail}

def strictDrop (G : Edges V) (c : ℕ) := beta G (nu G-c) < nu G

theorem brickRadiusThree (l : 1 ≤ p) (b : p ≤ a) :
    HasAllOnesSquare A p ↔ beta (brickReduction A p) 3 < nu (brickReduction A p) := by
  rw [paddedSquare]
  refine ⟨squareDrop l b,?_⟩
  intro d
  have n : 4 ≤ nu (brickReduction A p) := by rw [redNumber l b]; unfold redN ord; omega
  obtain ⟨M,x,y,i,j,u,m,t⟩ := (dropThree (redSupport _ _) (reductionBrick l b).2.2.1 n).mp d
  obtain ⟨r,h,s,k,w⟩ := orientHoles b i j u m t
  exact (missingRectangle l b h k w t).2.2

theorem brickReductionIff (A : Fin a → Fin a → Bool) (l : 1 ≤ p) (b : p ≤ a) :
    Brick (brickReduction A p) (redX a) ∧
    nu (brickReduction A p) = redN a ∧
    (HasAllOnesSquare A p ↔ strictDrop (brickReduction A p) (redN a-3)) ∧
    (HasAllOnesSquare A p ↔ beta (brickReduction A p) (nu (brickReduction A p) - (redN a-3)) ≤ redN a-1) := by
  have n := redNumber (A := A) l b
  have k : 4 ≤ redN a := by unfold redN ord; omega
  refine ⟨reductionBrick l b,n,?_,?_⟩
  · rw [strictDrop,show nu (brickReduction A p) - (redN a-3) = 3 by omega]
    exact brickRadiusThree l b
  rw [brickRadiusThree l b,show nu (brickReduction A p) - (redN a-3) = 3 by omega]
  omega

end C3
