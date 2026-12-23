module
public import MiddlePair

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {a p i j r s : ℕ} {A : Fin a → Fin a → Bool} {D E I J : Finset ℕ} {u v : Rail} {W : Edges Rail}

theorem squareMatching (b : p ≤ a) (hi : I ⊆ lows a) (hj : J ⊆ lows a)
    (ci : I.card = p+2) (cj : J.card = p+2) :
    ∃ W, PM (brickReduction A p) (redX a \ {posV (ord a),negV (ord a)}) W ∧
      (∀ r ∈ chosen a p, ∃ s ∈ J, {posV r,negV s} ∈ W) ∧
      (∀ s ∈ chosen a p, ∃ r ∈ I, {posV r,negV s} ∈ W) := by
  let U := range (ord a)
  let P := chosen a p
  have su : lows a ⊆ U := range_mono (by unfold ord; omega)
  have sp : P ⊆ U := (chosenHigh b).trans sdiff_subset
  have ds : Disjoint (lows a) P := disjoint_sdiff.mono_right (chosenHigh b)
  have sz : P.card = p+2 := chosenSize a p
  have subI := union_subset (hi.trans su) sp
  have subJ := union_subset sp (hj.trans su)
  obtain ⟨L,m,_,l⟩ := crossFill (G := brickReduction A p) (ci.trans sz.symm)
    (fun _ i _ j => allRows b (mem_range.mp (su (hi i))).le j)
  obtain ⟨R,r,q,_⟩ := crossFill (G := brickReduction A p) (sz.trans cj.symm)
    (fun _ i _ j => allCols b i (mem_range.mp (su (hj j))).le)
  have d := ds.mono_left hi
  have e := (ds.mono_left hj).symm
  have left := gridJoin m r d e
  have a1 : (U \ (I ∪ P)).card = U.card-2*(p+2) := by
    rw [card_sdiff_of_subset subI,card_union_of_disjoint d,ci,sz,two_mul]
  have a2 : (U \ (P ∪ J)).card = U.card-2*(p+2) := by
    rw [card_sdiff_of_subset subJ,card_union_of_disjoint e,cj,sz,two_mul]
  have h : (U \ (I ∪ P)) ∩ lows a ⊆ lows a \ I := by intro x; simp; tauto
  have k : (U \ (P ∪ J)) ∩ lows a ⊆ lows a \ J := by intro x; simp; tauto
  have z := Nat.add_le_add (card_le_card h) (card_le_card k)
  rw [card_sdiff_of_subset hi,card_sdiff_of_subset hj,ci,cj,show (lows a).card = dim a from card_range _] at z
  obtain ⟨F,f⟩ := ordinaryFill (A := A) b (sdiff_subset : U \ (I ∪ P) ⊆ U) sdiff_subset
    (a1.trans a2.symm) (z.trans (by rw [a1,show U.card = ord a from card_range _]; unfold ord dim; omega))
  have pm := gridJoin left f disjoint_sdiff disjoint_sdiff
  rw [Finset.union_sdiff_of_subset subI,Finset.union_sdiff_of_subset subJ] at pm
  have eq : redX a \ {posV (ord a),negV (ord a)} = grid U U := by
    change grid (range (ord a+1)) (range (ord a+1)) \ _ = _
    rw [gridDelete,range_add_one,erase_insert (by simp)]
  rw [eq]
  refine ⟨_,pm,?_,?_⟩
  · intro i h
    obtain ⟨j,u,v⟩ := q _ h
    exact ⟨_,u,mem_union_left _ (mem_union_right _ v)⟩
  intro j h
  obtain ⟨i,u,v⟩ := l _ h
  exact ⟨_,u,mem_union_left _ (mem_union_left _ v)⟩

theorem specialMates (b : p ≤ a) {F : Edges Rail} (f : PM (brickReduction A p) (redX a) F) :
    (∃ j ∈ chosen a p, {posV (ord a),negV j} ∈ F) ∧
    (∃ i ∈ chosen a p, {negV (ord a),posV i} ∈ F) := by
  have x : dim a < ord a := by unfold ord; omega
  have y : dim a+1 < ord a := by unfold ord; omega
  constructor
  · obtain ⟨e,l,h⟩ := memV.mp (f.2.symm.subset (rowMem.mpr le_rfl))
    rcases (mem_filter.mp (f.1.sub l)).2 with rfl|rfl|⟨i,j,rfl,t⟩
    · simp [bonus] at h; omega
    · simp [bonus] at h
    simp at h
    subst i
    rcases t with t|t|t
    · omega
    · exact ⟨_,t.2,l⟩
    have := highRange (chosenHigh b t.2)
    omega
  obtain ⟨e,l,h⟩ := memV.mp (f.2.symm.subset (colMem.mpr le_rfl))
  rcases (mem_filter.mp (f.1.sub l)).2 with rfl|rfl|⟨i,j,rfl,t⟩
  · simp [bonus] at h
  · simp [bonus] at h; omega
  simp at h
  subst j
  rcases t with t|t|t
  · omega
  · have := highRange (chosenHigh b t.2)
    omega
  exact ⟨_,t.2,mateSym l⟩

theorem squareDrop (l : 1 ≤ p) (b : p ≤ a) (q : rectangle A p) :
    beta (brickReduction A p) 3 < nu (brickReduction A p) := by
  obtain ⟨I,J,hi,hj,ci,cj,ones⟩ := q
  obtain ⟨W,w,r,c⟩ := squareMatching (A := A) b hi hj ci cj
  apply (dropThree (redSupport _ _) (reductionBrick l b).2.2.1 (by rw [redNumber l b]; unfold redN ord; omega)).mpr
  refine ⟨_,_,_,rowMem.mpr le_rfl,colMem.mpr le_rfl,posNeg _ _,w,?_⟩
  intro F f
  obtain ⟨⟨j,y,xj⟩,⟨i,x,yi⟩⟩ := specialMates b f
  obtain ⟨s,h,t⟩ := r _ x
  obtain ⟨z,g,k⟩ := c _ y
  have a1 := mem_range.mp (hi g)
  have a2 := mem_range.mp (hj h)
  have d : ({negV j,posV z} : Finset Rail) ≠ {posV i,negV s} := by
    intro e
    have u : posV z ∈ ({posV i,negV s} : Finset Rail) := e ▸
      (by simp : posV z ∈ ({negV j,posV z} : Finset Rail))
    simp at u
    have := highRange (chosenHigh b x)
    omega
  by_contra! no
  have a3 := crossOnly (forcedMiddle w.1 f w.2 xj yi (mateSym k) t d (by omega))
  have xz : z < ord a := by unfold ord; omega
  have ys : s < ord a := by unfold ord; omega
  rcases a3 with n|n|n
  · exact n.2.2 ⟨a1,a2,ones _ g _ h⟩
  · omega
  omega

end C3
