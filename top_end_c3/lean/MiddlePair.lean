module
public import PartnerSets

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {a p i j r s : ℕ} {A : Fin a → Fin a → Bool} {D E I J : Finset ℕ} {u v : Rail} {W : Edges Rail}

theorem forcedMiddle {a b c d : V} (m : Match G M) (f : PM G X F)
    (mv : verts M = X \ {x,y}) (l : {x,a} ∈ F) (r : {y,b} ∈ F)
    (u : {a,c} ∈ M) (w : {b,d} ∈ M) (n : ({a,c} : Finset V) ≠ {b,d})
    (small : (M \ F).card ≤ 2) : adj G c d := by
  have dis := edgeDist m u w n
  have a1 := pairDistinct m u
  have b1 := pairDistinct m w
  have cover (e) (i : e ∈ M) (z) (h : z ∈ e) : z ∈ X ∧ z ≠ x ∧ z ≠ y := by
    simpa using mv.subset (memV.mpr ⟨_,i,h⟩)
  obtain ⟨cv,cx,cy⟩ := cover _ u c (by simp)
  obtain ⟨_,_,dy⟩ := cover _ w d (by simp)
  have left : {a,c} ∉ F := fun k => cx (mateEq f.1 k (mateSym l))
  have right : {b,d} ∉ F := fun k => dy (mateEq f.1 k (mateSym r))
  have eq : M \ F = ({{a,c},{b,d}} : Edges V) :=
    (eq_of_subset_of_card_le (by simp [insert_subset_iff,u,w,left,right]) (by rw [card_pair n]; exact small)).symm
  have z : c ≠ b := fun h => disjoint_left.mp dis (by simp : c ∈ ({a,c} : Finset V)) (by simp [h])
  obtain ⟨q,k⟩ := mateExists f.1 (f.2.symm.subset cv)
  have nx : q ≠ x := by
    rintro rfl
    exact a1 (mateEq f.1 l (mateSym k))
  have ny : q ≠ y := by
    rintro rfl
    exact z (mateEq f.1 (mateSym k) r)
  have qa : q ≠ a := by
    rintro rfl
    exact left (mateSym k)
  have qb : q ≠ b := by
    rintro rfl
    exact cy (mateEq f.1 (mateSym k) (mateSym r))
  have qx := f.2.subset (memV.mpr ⟨_,k,(by simp : q ∈ ({c,q} : Finset V))⟩)
  obtain ⟨e,i,t⟩ := memV.mp (mv.symm.subset (mem_sdiff.mpr ⟨qx,by simp [nx,ny]⟩))
  have ne : e ∉ F := by
    intro p
    have h := f.1.uniq p k t (by simp : q ∈ ({c,q} : Finset V))
    subst e
    exact qa (mateEq m i (mateSym u))
  have t1 := eq.subset (mem_sdiff.mpr ⟨i,ne⟩)
  have qc := Ne.symm (pairDistinct f.1 k)
  have e1 : q = d := by
    simp only [mem_insert,mem_singleton] at t1
    rcases t1 with rfl|rfl <;> simp at t <;> tauto
  subst q
  exact ⟨pairDistinct f.1 k,f.1.sub k⟩

theorem crossFill {G : Edges Rail} (s : I.card = J.card)
    (t : ∀ i ∈ I, ∀ j ∈ J, adj G (posV i) (negV j)) :
    ∃ M, PM G (grid I J) M ∧ (∀ i ∈ I, ∃ j ∈ J, {posV i,negV j} ∈ M) ∧
      (∀ j ∈ J, ∃ i ∈ I, {posV i,negV j} ∈ M) := by
  induction I using Finset.induction_on generalizing J with
  | empty =>
    rw [card_empty] at s
    rw [card_eq_zero.mp s.symm]
    exact ⟨∅,⟨blank _,by simp [grid,verts]⟩,by simp,by simp⟩
  | @insert i I n ih =>
    rw [card_insert_of_notMem n] at s
    obtain ⟨j,b⟩ := card_pos.mp (by omega : 0 < J.card)
    obtain ⟨M,m,r,c⟩ := ih (J := J.erase j) (by rw [card_erase_of_mem b]; omega)
      (fun _ h _ k => t _ (mem_insert_of_mem h) _ (mem_erase.mp k).2)
    refine ⟨_,pmInsert (M := M) (t i (mem_insert_self _ _) j b) (by simp [grid])
      (by simp [grid,b]) (by rw [gridDelete,erase_insert n]; exact m),?_,?_⟩
    · intro x a
      rcases mem_insert.mp a with rfl|a
      · exact ⟨_,b,mem_insert_self _ _⟩
      obtain ⟨y,h,l⟩ := r _ a
      exact ⟨_,(mem_erase.mp h).2,mem_insert_of_mem l⟩
    intro y a
    by_cases z : y = j
    · subst y
      exact ⟨_,mem_insert_self _ _,mem_insert_self _ _⟩
    obtain ⟨x,h,l⟩ := c _ (mem_erase.mpr ⟨z,a⟩)
    exact ⟨_,mem_insert_of_mem h,mem_insert_of_mem l⟩

theorem gridJoin {M N G : Edges Rail} (m : PM G (grid I J) M) (n : PM G (grid D E) N)
    (u : Disjoint I D) (v : Disjoint J E) : PM G (grid (I ∪ D) (J ∪ E)) (M ∪ N) := by
  have d : Disjoint (grid I J) (grid D E) := by
    apply disjoint_left.mpr
    intro x i j
    obtain ⟨s,b⟩ := x
    cases b
    · change negV s ∈ _ at i j
      simp [grid] at i j
      exact disjoint_left.mp v i j
    change posV s ∈ _ at i j
    simp [grid] at i j
    exact disjoint_left.mp u i j
  have eq : grid (I ∪ D) (J ∪ E) = grid I J ∪ grid D E := by
    simp only [grid,image_union]
    ac_rfl
  rw [eq]
  exact joinPM m n d

end C3
