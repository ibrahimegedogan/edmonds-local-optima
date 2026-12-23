module
public import MarkerBlocks

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f Z R D : Finset V} {x y z a b : V}

def markerAt (G : Edges V) (X : Finset V) (x : V) :=
  if h : ∃ R ∈ manyRows G X, x ∈ bunch G X R then h.choose else rows G X x

def markerVerts (G : Edges V) (X : Finset V) := X.image (markerAt G X)
def fiberAt (G : Edges V) (X R : Finset V) := X.filter fun x => markerAt G X x = R

def projected (G : Edges V) (X : Finset V) (M : Edges V) :=
  (M.image (image (markerAt G X))).filter fun e => e.card = 2

theorem markerOn (p : Elementary G X) (f : BlockForm G X Z)
    (j : R ∈ manyRows G X) (u : x ∈ bunch G X R) : markerAt G X x = R := by
  have h : ∃ T ∈ manyRows G X, x ∈ bunch G X T := ⟨_,j,u⟩
  rw [markerAt,dite_eq_left h]
  exact bunchEqual p f h.choose_spec.1 j h.choose_spec.2 u

theorem fiberData (p : Elementary G X) (f : BlockForm G X Z) (i : R ∈ markerVerts G X) :
    (∃ a ∈ X, rows G X a = R) ∧ fiberAt G X R = bunch G X R ∧
    (satellites G X R).card + 1 = R.card := by
  by_cases j : R ∈ manyRows G X
  · obtain ⟨⟨a,k,rfl⟩,h⟩ := manyMem.mp j
    refine ⟨⟨a,k,rfl⟩,?_,(f a k h).2.2.2⟩
    ext x
    constructor
    · intro l
      obtain ⟨v,w⟩ := mem_filter.mp l
      unfold markerAt at w
      split at w
      next t => exact w ▸ t.choose_spec.2
      next => exact mem_union_left _ (w ▸ (show x ∈ rows G X x from mem_insert_self _ _))
    intro l
    have sub : bunch G X (rows G X a) ⊆ X := union_subset (rowBarrier p.1 k).1 (filter_subset _ _)
    exact mem_filter.mpr ⟨sub l,markerOn p f j l⟩
  obtain ⟨x,k,e⟩ := mem_image.mp i
  have root : rows G X x = R := by
    unfold markerAt at e
    split at e
    next h => exact (j (e ▸ h.choose_spec.1)).elim
    exact e
  have small : R.card = 1 := by
    have t : 0 < R.card := card_pos.mpr ⟨x,root ▸ mem_insert_self _ _⟩
    exact by_contra fun h => j (manyMem.mpr ⟨⟨_,k,root⟩,by omega⟩)
  have z : satellites G X R = ∅ := eq_empty_iff_forall_notMem.mpr
    fun _ l => by have := (mem_filter.mp l).2.1; omega
  have eq : R = {x} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr
    (show x ∈ R from root ▸ mem_insert_self _ _)) (by simp [small])).symm
  refine ⟨⟨_,k,root⟩,?_,by rw [z,card_empty,small]⟩
  rw [bunch,z,union_empty]
  apply Subset.antisymm
  · intro y t
    have u := (mem_filter.mp t).2
    unfold markerAt at u
    split at u
    next h => exact (j (u ▸ h.choose_spec.1)).elim
    exact u ▸ (show y ∈ rows G X y from mem_insert_self _ _)
  intro y t
  have r := mem_singleton.mp (eq ▸ t : y ∈ ({x} : Finset V))
  exact r.symm ▸ (show x ∈ fiberAt G X R from mem_filter.mpr ⟨k,e⟩)

theorem rowMarker (p : Elementary G X) (f : BlockForm G X Z) (i : x ∈ X) (j : y ∈ rows G X x) :
    markerAt G X x = markerAt G X y := by
  by_cases h : x = y
  · rw [h]
  have t := card_le_card (show ({x,y} : Finset V) ⊆ rows G X x from
    insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr j))
  rw [card_pair h] at t
  have k := manyMem.mpr (show (∃ a ∈ X, rows G X a = rows G X x) ∧ _ from ⟨⟨x,i,rfl⟩,t⟩)
  exact (markerOn p f k (mem_union_left _ (mem_insert_self _ _))).trans
    (markerOn p f k (mem_union_left _ j)).symm

theorem rowNotSatellite (p : Elementary G X) (f : BlockForm G X Z)
    (i : R ∈ markerVerts G X) (j : x ∈ R) (T) (k : T ∈ markerVerts G X) : x ∉ satellites G X T := by
  intro t
  have e := (fiberData p f k).2.1.symm.subset (mem_union_right _ t)
  have h := (fiberData p f i).2.1.symm.subset (mem_union_left _ j)
  have b := (mem_filter.mp e).2.symm.trans (mem_filter.mp h).2
  exact (mem_filter.mp t).2.2.1 (b.symm ▸ j)

theorem markerBoundary (p : Elementary G X) (f : BlockForm G X Z)
    (m : PM G (X \ D) M) (s : ∀ R ∈ markerVerts G X, Disjoint D (satellites G X R))
    (i : R ∈ markerVerts G X) :
    (boundary M (fiberAt G X R)).card = if Disjoint D (fiberAt G X R) then 1 else 0 := by
  obtain ⟨_,eq,h⟩ := fiberData p f i
  let H := satellites G X R
  let B := fiberAt G X R
  have hs : H ⊆ B := by rw [show B = bunch G X R from eq]; exact subset_union_right
  have sub : B ⊆ X := filter_subset _ _
  have v : H ⊆ verts M := by
    rw [m.2]; exact fun _ j => mem_sdiff.mpr ⟨sub (hs j),disjoint_left.mp (s _ i).symm j⟩
  have go (x) (j : x ∈ H) (y) (a : adj M x y) : y ∈ R :=
    (mem_filter.mp j).2.2.2 y (mem_sdiff.mp (m.2.subset (memV.mpr ⟨_,a.2,by simp⟩))).1
      ⟨a.1,m.1.sub a.2⟩
  have no : inside M H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e t
    obtain ⟨j,r⟩ := mem_filter.mp t
    obtain ⟨x,y,d,rfl⟩ := card_eq_two.mp (m.1.two _ j)
    exact (mem_filter.mp (r (show y ∈ ({x,y} : Finset V) by simp))).2.2.1
      (go _ (r (mem_insert_self _ _)) _ ⟨d,j⟩)
  have inc : boundary M H ⊆ inside M B := by
    intro e j
    obtain ⟨x,k,y,_,a,rfl⟩ := crossPairIn m.1.two j
    refine mem_filter.mpr ⟨a.2,insert_subset (hs k) (singleton_subset_iff.mpr ?_)⟩
    exact eq.symm.subset (mem_union_left _ (go x k y a))
  have r := shoreCount m.1 H
  rw [inter_eq_right.mpr v,no,card_empty] at r
  have b : B.card = R.card + H.card := by
    rw [show B = R ∪ H from eq,card_union_of_disjoint
      (disjoint_left.mpr fun _ j t => (mem_filter.mp t).2.2.1 j)]
  have count := shoreCount m.1 B
  have le := card_le_card inc
  change H.card + 1 = R.card at h
  change (boundary M B).card = if Disjoint D B then 1 else 0
  split
  next a =>
    have bv : B ⊆ verts M := by rw [m.2]; exact fun _ j => mem_sdiff.mpr ⟨sub j,disjoint_left.mp a.symm j⟩
    rw [inter_eq_right.mpr bv] at count
    omega
  next a =>
    have lt : (verts M ∩ B).card < B.card := by
      apply card_lt_card
      refine ⟨inter_subset_right,fun z => a (disjoint_left.mpr fun _ j k => ?_)⟩
      exact (mem_sdiff.mp (m.2.subset (mem_inter.mp (z k)).1)).2 j
    omega



theorem markerCross (k : e.card = 2) (u : e ⊆ X) :
    crosses (fiberAt G X R) e ↔ (e.image (markerAt G X)).card = 2 ∧ R ∈ e.image (markerAt G X) := by
  obtain ⟨a,b,n,rfl⟩ := card_eq_two.mp k
  have av := u (mem_insert_self _ _)
  have bv := u (show b ∈ ({a,b} : Finset V) by simp)
  rw [pairCross n,image_insert,image_singleton]
  by_cases h : markerAt G X a = markerAt G X b
  · simp [fiberAt,av,bv,h]
  rw [card_pair h]
  simp only [fiberAt,mem_filter,av,bv,mem_insert,mem_singleton]
  grind

theorem markerProjection (p : Elementary G X) (f : BlockForm G X Z)
    (m : PM G (X \ D) M) (dx : D ⊆ X) (s : ∀ R ∈ markerVerts G X, Disjoint D (satellites G X R)) :
    PM (projected G X G) (markerVerts G X \ D.image (markerAt G X)) (projected G X M) := by
  have mv := m.2.subset.trans sdiff_subset
  have atEdge (e) (i : e ∈ M) : e ⊆ X := fun _ j => mv (memV.mpr ⟨_,i,j⟩)
  have mem (A) (i : A ∈ projected G X M) (R) (j : R ∈ A) :
      R ∈ markerVerts G X ∧ ∃ e ∈ boundary M (fiberAt G X R), e.image (markerAt G X) = A := by
    obtain ⟨l,k⟩ := mem_filter.mp i
    obtain ⟨e,b,rfl⟩ := mem_image.mp l
    exact ⟨image_mono _ (atEdge e b) j,_,mem_filter.mpr
      ⟨b,(markerCross (m.1.two _ b) (atEdge _ b)).mpr ⟨k,j⟩⟩,rfl⟩
  refine ⟨⟨filter_subset_filter _ (image_mono _ m.1.sub),fun _ i => (mem_filter.mp i).2,?_⟩,?_⟩
  · intro A B R a b i j
    obtain ⟨u,e,k,rfl⟩ := mem A a R i
    obtain ⟨_,d,l,rfl⟩ := mem B b R j
    have le : (boundary M (fiberAt G X R)).card ≤ 1 := by
      rw [markerBoundary p f m s u]; split <;> decide
    rw [card_le_one.mp le e k d l]
  ext R
  constructor
  · intro h
    obtain ⟨A,i,j⟩ := memV.mp h
    obtain ⟨u,e,l,_⟩ := mem A i R j
    have nz := card_pos.mpr (show (boundary M (fiberAt G X R)).Nonempty from ⟨_,l⟩)
    rw [markerBoundary p f m s u] at nz
    refine mem_sdiff.mpr ⟨u,?_⟩
    intro h
    obtain ⟨y,k,eq⟩ := mem_image.mp h
    have v : y ∈ X := dx k
    have n : ¬Disjoint D (fiberAt G X R) := not_disjoint_iff.mpr ⟨_,k,mem_filter.mpr ⟨v,eq⟩⟩
    simp [n] at nz
  intro h
  obtain ⟨u,v⟩ := mem_sdiff.mp h
  have d : Disjoint D (fiberAt G X R) := disjoint_left.mpr
    fun _ i j => v (mem_image.mpr ⟨_,i,(mem_filter.mp j).2⟩)
  obtain ⟨e,l⟩ := card_pos.mp (show 0 < (boundary M (fiberAt G X R)).card from by
    rw [markerBoundary p f m s u,ite_eq_left d]; decide)
  obtain ⟨i,j⟩ := mem_filter.mp l
  obtain ⟨k,b⟩ := (markerCross (m.1.two _ i) (atEdge e i)).mp j
  exact memV.mpr ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ i,k⟩,b⟩

theorem projectPerfect (p : Elementary G X) (f : BlockForm G X Z) (m : PM G X M) :
    PM (projected G X G) (markerVerts G X) (projected G X M) := by
  simpa using markerProjection p f (D := ∅) (by simpa using m : PM G (X \ ∅) M)
    (empty_subset _) (by simp)

theorem markerBicritical (p : Elementary G X) (f : BlockForm G X Z) :
    Bicritical (projected G X G) (markerVerts G X) := by
  intro R i T j ne
  obtain ⟨a,k,r⟩ := (fiberData p f i).1
  obtain ⟨b,l,t⟩ := (fiberData p f j).1
  have ar : a ∈ R := r ▸ (show a ∈ rows G X a from mem_insert_self _ _)
  have bt : b ∈ T := t ▸ (show b ∈ rows G X b from mem_insert_self _ _)
  have ra := (mem_filter.mp ((fiberData p f i).2.1.symm.subset (mem_union_left _ ar))).2
  have tb := (mem_filter.mp ((fiberData p f j).2.1.symm.subset (mem_union_left _ bt))).2
  have out : b ∉ rows G X a := fun h => ne (ra.symm.trans ((rowMarker p f k h).trans tb))
  obtain ⟨M,m⟩ := (deletableOutside p k l out).2
  have u := markerProjection p f m (by simp [insert_subset_iff,k,l]) (by
    intro S h
    simp [disjoint_insert_left,rowNotSatellite p f i ar S h,rowNotSatellite p f j bt S h])
  rw [image_insert,image_singleton,ra,tb] at u
  refine ⟨_,u.1,u.2.trans ?_⟩
  congr 3
  all_goals exact Subsingleton.elim _ _

end General
