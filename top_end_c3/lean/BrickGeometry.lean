module
public import LayerMetric

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {pot : V → ℚ} {zt : Finset V → ℚ} {i j m : ℕ}

theorem layerCosts (b : Brick G X) (d : Dual G X L (pmVec M) pot zt)
    (v : tau X L pot zt ≤ 2) (a1 : a ∈ X) (e : adj G a z)
    (w : {a,z} ∈ M) (h : pot a ≤ pot z) (r : loadCut L zt {a,z} = 0)
    (t : slack L (pmVec M) pot zt {a,z} ≤ 1/100) :
    units pot a ≤ 505 ∧ units pot z ≤ 1510 ∧ units pot a + units pot z ≤ 1010 := by
  have f := brickLower b d v a1 e
  rw [slack,sum_pair e.1,r] at t
  simp only [pmVec,ite_eq_left w] at t f
  have x := Rat.floor_le (1000 * pot a)
  have y := Rat.floor_le (1000 * pot z)
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (by unfold units; linarith : ((units pot a : ℤ) : ℚ) ≤ 505)
  · exact_mod_cast (by unfold units; linarith : ((units pot z : ℤ) : ℚ) ≤ 1510)
  exact_mod_cast (by unfold units; linarith : (units pot a : ℚ) + units pot z ≤ 1010)

theorem brickGeometry (b : Brick G X) (p : PM G (X \ {x,y}) M)
    (i : x ∈ X) (j : y ∈ X) (n : x ≠ y) (ok : Score G X M 2) (size : 8430 < X.card) :
    ∃ rank cost lo hi, Geometry G X rank cost lo hi := by
  let m := X.card / 2
  have sz : X.card = 2*m := by have := pmEven b.2.2.1; unfold m; omega
  obtain ⟨_,L,pot,zt,_,l,d,_,v,_⟩ := C3.optimalLaminar b.1 b.2.1 b.2.2.1 i ok
  norm_num at v
  obtain ⟨D,r,run⟩ := extractRun b d v l i j n p sz (by omega)
  have chain (u) (a : u < 14) (w) (h : w < 14) (t : u ≤ w) : D u ⊆ D w := by
    have l1 := run u a
    have l2 := run w h
    exact slotNested d l p i j n l1.1 l2.1 (by rw [l1.2.2.1,l2.2.2.1]; omega)
  have layer (k : ℕ) (u : 1 ≤ k) (t : k ≤ 13) :
      ∃ a z, a ∈ X ∧ z ∈ X ∧ level D a = k ∧ level D z = k ∧ adj G a z ∧
      units pot a ≤ 505 ∧ units pot z ≤ 1510 ∧ units pot a + units pot z ≤ 1010 ∧
      ∀ w, level D w = k → w = a ∨ w = z := by
    have prev := run (k-1) (by omega)
    have next := run k (by omega)
    have sub := chain (k-1) (by omega) k (by omega) (by omega)
    let Q := D k \ D (k-1)
    have sc : slot (D (k-1))+1 = slot (D k) := by rw [prev.2.2.1,next.2.2.1]; omega
    have two : Q.card = 2 := by
      unfold Q
      rw [card_sdiff_of_subset sub,(slotSize d l sz next.1).1,
        (slotSize d l sz prev.1).1]
      omega
    have sel := layerSelected d l p i j n prev.1 next.1 two
    have pay : slack L (pmVec M) pot zt Q ≤ 1/100 := by
      by_contra! hi
      exact next.2.2.2 (mem_image.mpr ⟨_,mem_filter.mpr ⟨sel,hi⟩,
        (firstAffected d l p i j n prev.1 next.1 sc).trans next.2.2.1⟩)
    have spec (x) : x ∈ Q ↔ level D x = k := by
      unfold Q
      rw [mem_sdiff,← levelAt chain (show k < 14 by omega),← levelAt chain (show k-1 < 14 by omega)]
      omega
    have pick : ∃ a z, a ≠ z ∧ Q = {a,z} ∧ pot a ≤ pot z := by
      obtain ⟨a,z,e,h⟩ := card_eq_two.mp two
      rcases le_total (pot a) (pot z) with g|g
      · exact ⟨_,_,e,h,g⟩
      exact ⟨_,_,Ne.symm e,h.trans (pair_comm _ _),g⟩
    obtain ⟨a,z,e,h,g⟩ := pick
    have nv := (mem_filter.mp next.1).1
    have qv : Q ⊆ X := sdiff_subset.trans (d.1 _ nv).1
    have aQ : a ∈ Q := h.symm.subset (mem_insert_self _ _)
    have zQ : z ∈ Q := h.symm.subset (by simp)
    have w : {a,z} ∈ M := h ▸ sel
    have edge : adj G a z := ⟨e,p.1.sub w⟩
    have flat := flatLoad d l (mem_filter.mp prev.1).1 nv sub h e
    rw [h] at pay
    obtain ⟨a1,a2,a3⟩ := layerCosts b d v (qv aQ) edge w g flat pay
    exact ⟨_,_,qv aQ,qv zQ,(spec _).mp aQ,(spec _).mp zQ,edge,a1,a2,a3,
      fun w e => by simpa only [mem_insert,mem_singleton] using h.subset ((spec w).mpr e)⟩
  let _ : Nonempty V := ⟨x⟩
  choose! lo hi h using layer
  refine ⟨level D,units pot,lo,hi,?_,fun _ _ e => levelEdge d run e,h⟩
  intro z k
  have r := (brickBounds b d v l k).2
  have s : (units pot z : ℚ) ≤ 2000 := (Rat.floor_le _).trans (by linarith)
  exact_mod_cast s

end C3
