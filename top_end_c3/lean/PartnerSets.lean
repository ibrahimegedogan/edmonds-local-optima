module
public import FreeEnds

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {a p i j r s : ℕ} {A : Fin a → Fin a → Bool} {D E I J : Finset ℕ} {u v : Rail} {W : Edges Rail}

def pool (a p i) := if i = ord a then chosen a p else highs a

theorem poolSize (l : 1 ≤ p) (b : p ≤ a) (i) :
    p+2 ≤ (pool a p i).card ∧ ((pool a p i).card ≤ dim a+1 → i = ord a) ∧
    3 ≤ (pool a p i).card := by
  unfold pool
  split
  · rw [chosenSize]; omega
  rw [highSize]
  unfold dim
  omega

theorem poolRow (b : p ≤ a) (x : i ≤ ord a) (s : j ∈ pool a p i) :
    adj (brickReduction A p) (posV i) (negV j) := by
  unfold pool at s
  split at s
  · exact allRows b x s
  exact highCol b (by omega) s

theorem poolCol (b : p ≤ a) (y : j ≤ ord a) (s : i ∈ pool a p j) :
    adj (brickReduction A p) (posV i) (negV j) := by
  unfold pool at s
  split at s
  · exact allCols b s y
  exact highRow b s (by omega)

theorem partnerSets (b : p ≤ a) (x : i ≤ ord a) (y : j ≤ ord a)
    (m : PM (brickReduction A p) (redX a \ {posV i,negV j}) W)
    (t : Resistant (brickReduction A p) (redX a) W) :
    ∃ I J : Finset ℕ, I.card = (pool a p i).card ∧ J.card = (pool a p j).card ∧
      (∀ r ∈ I, r ≤ ord a ∧ r ≠ i) ∧ (∀ s ∈ J, s ≤ ord a ∧ s ≠ j) ∧
      ∀ r ∈ I, ∀ s ∈ J, ¬adj (brickReduction A p) (posV r) (negV s) := by
  have u := rowMem.mpr x
  have v := colMem.mpr y
  have n := noFirst u v m t
  obtain ⟨f,g⟩ := excludeBonuses b x y m t
  have cross (e) (w : e ∈ W) : ∃ r s, e = {posV r,negV s} := by
    rcases (mem_filter.mp (m.1.sub w)).2 with z|z|⟨r,s,z,_⟩
    · exact (f (z ▸ w)).elim
    · exact (g (z ▸ w)).elim
    exact ⟨_,_,z⟩
  have left (s) (a1 : s ∈ pool a p i) : ∃ r, {posV r,negV s} ∈ W := by
    have q := poolRow (A := A) b x a1
    have d : s ≠ j := fun z => n (z ▸ q)
    have h := (redSupport _ _) (memV.mpr ⟨_,q.2,(by simp : negV s ∈ ({posV i,negV s} : Finset Rail))⟩)
    obtain ⟨e,w,l⟩ := memV.mp (m.2.symm.subset (show negV s ∈ redX a \ {posV i,negV j}
      by exact mem_sdiff.mpr ⟨h,by simp [d]⟩))
    obtain ⟨r,z,rfl⟩ := cross _ w
    simp at l
    exact ⟨r,l.symm ▸ w⟩
  have right (r) (a1 : r ∈ pool a p j) : ∃ s, {posV r,negV s} ∈ W := by
    have q := poolCol (A := A) b y a1
    have d : r ≠ i := fun z => n (z ▸ q)
    have h := (redSupport _ _) (memV.mpr ⟨_,q.2,mem_insert_self _ _⟩)
    obtain ⟨e,w,l⟩ := memV.mp (m.2.symm.subset (show posV r ∈ redX a \ {posV i,negV j}
      by exact mem_sdiff.mpr ⟨h,by simp [d]⟩))
    obtain ⟨z,s,rfl⟩ := cross _ w
    simp at l
    exact ⟨s,l.symm ▸ w⟩
  choose! F aF using left
  choose! H aH using right
  refine ⟨(pool a p i).image F,(pool a p j).image H,card_image_iff.mpr ?_,
    card_image_iff.mpr ?_,?_,?_,?_⟩
  · intro s l r h eq
    exact negInj (mateEq m.1 (aF s l) (by rw [eq]; exact aF r h))
  · intro s l r h eq
    exact posInj (mateEq m.1 (mateSym (aH s l)) (by rw [eq]; exact mateSym (aH r h)))
  · intro r h
    obtain ⟨s,l,rfl⟩ := mem_image.mp h
    have z := m.2.subset (memV.mpr ⟨_,aF _ l,mem_insert_self _ _⟩)
    simpa using z
  · intro s h
    obtain ⟨r,l,rfl⟩ := mem_image.mp h
    have z := m.2.subset (memV.mpr ⟨_,aH _ l,(by simp : negV (H r) ∈ ({posV r,negV (H r)} : Finset Rail))⟩)
    simpa using z
  intro r h s k link
  obtain ⟨z,l,rfl⟩ := mem_image.mp h
  obtain ⟨w,r,rfl⟩ := mem_image.mp k
  have c := poolRow (A := A) b x l
  have e := poolCol (A := A) b y r
  have d : ({negV z,posV (F z)} : Finset Rail) ≠ {negV (H w),posV w} := by
    intro eq
    have q : posV (F z) ∈ ({negV (H w),posV w} : Finset Rail) := eq ▸
      (by simp : posV (F z) ∈ ({negV z,posV (F z)} : Finset Rail))
    simp at q
    exact noSecond u v m t (posNeg _ _) (mateSym (aF _ l)) c (by rw [q]; exact e)
  exact patchThree u v m t (posNeg _ _) (mateSym (aF _ l)) (mateSym (aH _ r)) d c link e

theorem missingRectangle (l : 1 ≤ p) (b : p ≤ a) (x : i ≤ ord a) (y : j ≤ ord a)
    (m : PM (brickReduction A p) (redX a \ {posV i,negV j}) W)
    (t : Resistant (brickReduction A p) (redX a) W) : i = ord a ∧ j = ord a ∧ rectangle A p := by
  obtain ⟨I,J,u,v,d,e,n⟩ := partnerSets b x y m t
  have r := poolSize l b i
  have s := poolSize l b j
  have ordOne (D : Finset ℕ) (h : 3 ≤ D.card) (a1 : ∀ z ∈ D, z ≤ ord a) :
      ∃ z ∈ D, z < ord a := by
    by_contra! no
    have f : D.card ≤ 1 := card_le_one.mpr (fun x w y t => by
      have := a1 x w; have := a1 y t; have := no _ w; have := no _ t; omega)
    omega
  obtain ⟨z,h,o⟩ := ordOne I (by omega) (fun _ w => (d _ w).1)
  obtain ⟨w,k,q⟩ := ordOne J (by omega) (fun _ w => (e _ w).1)
  have left (r) (p1 : r ∈ I) : r < dim a ∨ r = ord a := by
    have := (d _ p1).1
    by_contra! no
    exact n r p1 w k (highRow b (mem_sdiff.mpr
      ⟨mem_range.mpr (by omega),by simp [lows,no.1]⟩) q)
  have right (r) (p1 : r ∈ J) : r < dim a ∨ r = ord a := by
    have := (e _ p1).1
    by_contra! no
    exact n z h r p1 (highCol b o (mem_sdiff.mpr
      ⟨mem_range.mpr (by omega),by simp [lows,no.1]⟩))
  have bound (D : Finset ℕ) (a1 : ∀ r ∈ D, r < dim a ∨ r = ord a) : D.card ≤ dim a+1 := by
    have sub : D ⊆ insert (ord a) (lows a) := fun _ t => mem_insert.mpr
      ((a1 _ t).symm.imp_right mem_range.mpr)
    exact (card_le_card sub).trans ((card_insert_le _ _).trans_eq (by rw [lows,card_range]))
  have hi := r.2.1 (u ▸ bound I left)
  have hj := s.2.1 (v ▸ bound J right)
  have li (z) (p : z ∈ I) := (left _ p).resolve_right (hi ▸ (d _ p).2)
  have lj (z) (p : z ∈ J) := (right _ p).resolve_right (hj ▸ (e _ p).2)
  refine ⟨hi,hj,I,J,fun _ p => mem_range.mpr (li _ p),fun _ p => mem_range.mpr (lj _ p),
    by rw [u,hi,pool,ite_eq_left rfl,chosenSize],by rw [v,hj,pool,ite_eq_left rfl,chosenSize],?_⟩
  intro z r w s
  by_contra no
  have a1 := li z r
  have a2 := lj w s
  exact n z r w s (redCross b (.inl ⟨by unfold ord; omega,by unfold ord; omega,fun h => no h.2.2⟩))

end C3
