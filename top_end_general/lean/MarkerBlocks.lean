module
public import BoundedDecision

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {R Z : Finset V}

def satellites (G : Edges V) (X R : Finset V) :=
  X.filter fun x => 2 ≤ R.card ∧ x ∉ R ∧ ∀ y ∈ X, adj G x y → y ∈ R

def bunch (G : Edges V) (X R : Finset V) := R ∪ satellites G X R

def BlockForm (G : Edges V) (X Z : Finset V) :=
  ∀ a ∈ X, 2 ≤ (rows G X a).card →
    (rows G X a).card ≤ 3 ∧ Disjoint Z (rows G X a) ∧
    satellites G X (rows G X a) ⊆ Z ∧
    (satellites G X (rows G X a)).card + 1 = (rows G X a).card

theorem blockSatellites (p : Elementary G X) (i : a ∈ X) (r : R = rows G X a)
    (q : RowBlock G M X Z R U) :
    satellites G X R = (X \ R) \ U ∧ satellites G X R ⊆ Z ∧
      (satellites G X R).card + 1 = R.card := by
  obtain ⟨size,_,_,j,_,big,_,other,_⟩ := q
  have b (x) (k : x ∈ (X \ R) \ U) :
      x ∈ Z ∧ ∀ y ∈ X, adj G x y → y ∈ R := by
    obtain ⟨h,n⟩ := mem_sdiff.mp k
    obtain ⟨T,t,w⟩ := blockExists G h
    obtain ⟨one,z⟩ := other T t (fun l => n (l ▸ w))
    refine ⟨z w,fun y v l => by_contra fun u => l.1 ?_⟩
    exact card_le_one.mp one.le x w y ((memBlocks.mp t).1.2 x w y (mem_sdiff.mpr ⟨v,u⟩) l)
  have eq : satellites G X R = (X \ R) \ U := by
    ext x
    constructor
    · intro k
      obtain ⟨h,_,n,l⟩ := mem_filter.mp k
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h,n⟩,fun t => ?_⟩
      obtain ⟨y,v,d⟩ := differentNeighbor (memBlocks.mp j).2 (by omega) t
      obtain ⟨yv,yr⟩ := mem_sdiff.mp ((memBlocks.mp j).1.1 v)
      exact yr (l y yv d)
    intro k
    obtain ⟨v,n⟩ := mem_sdiff.mp (mem_sdiff.mp k).1
    exact mem_filter.mpr ⟨v,by omega,n,(b _ k).2⟩
  rw [eq]
  refine ⟨rfl,fun _ h => (b _ h).1,?_⟩
  have cnt := (elementaryColumns p i).2.1
  rw [← r] at cnt
  have k := columnPartition G (X \ R) (X \ R)
  rw [inter_self,← sum_erase_add _ _ j,inter_eq_right.mpr (memBlocks.mp j).1.1] at k
  rw [sum_congr rfl (show ∀ T ∈ (blocks G (X \ R)).erase U, ((X \ R) ∩ T).card = 1 by
    intro T h
    obtain ⟨n,l⟩ := mem_erase.mp h
    rw [inter_eq_right.mpr (memBlocks.mp l).1.1,(other T l n).1])] at k
  simp [card_erase_of_mem j,cnt] at k
  rw [card_sdiff_of_subset (memBlocks.mp j).1.1]; omega

theorem blockFormOfLarge (p : Elementary G X) (m : PM G (X \ Z) M) (z : Z ⊆ X)
    (sz : Z.card = 2) (ok : ScoreOne G X M) (ns : ∀ S, ¬Split G M X S)
    (large : 10 < X.card) : BlockForm G X Z := by
  intro a i b
  obtain ⟨U,q⟩ := exceptionalRows p i rfl b m z sz ok ns large
  have f := blockSatellites p i rfl q
  exact ⟨by have := q.1; omega,disjoint_iff_inter_eq_empty.mpr q.2.1,f.2⟩

def manyRows (G : Edges V) (X : Finset V) := (X.image (rows G X)).filter fun R => 2 ≤ R.card

theorem manyMem : R ∈ manyRows G X ↔ (∃ a ∈ X, rows G X a = R) ∧ 2 ≤ R.card :=
  mem_filter.trans (and_congr_left' mem_image)

theorem bunchEqual (p : Elementary G X) (f : BlockForm G X Z)
    (i : R ∈ manyRows G X) (j : S ∈ manyRows G X) (l : x ∈ bunch G X R)
    (k : x ∈ bunch G X S) : R = S := by
  obtain ⟨⟨a,av,rfl⟩,u⟩ := manyMem.mp i
  obtain ⟨⟨b,bv,rfl⟩,v⟩ := manyMem.mp j
  have A := f a av u
  have B := f b bv v
  rcases mem_union.mp l with h|h <;> rcases mem_union.mp k with t|t
  · exact (sameRows p av h).symm.trans (sameRows p bv t)
  · exact (disjoint_left.mp A.2.1 (B.2.2.1 t) h).elim
  · exact (disjoint_left.mp B.2.1 (A.2.2.1 h) t).elim
  obtain ⟨M,m⟩ := p.1
  obtain ⟨y,d,e⟩ := matePair m.1 (m.2.symm.subset (mem_filter.mp h).1)
  have yv := m.2.subset (memV.mpr ⟨_,e,show y ∈ ({x,y} : Finset V) by simp⟩)
  exact (sameRows p av ((mem_filter.mp h).2.2.2 _ yv d)).symm.trans
    (sameRows p bv ((mem_filter.mp t).2.2.2 _ yv d))

theorem markerCases (p : Elementary G X) (f : BlockForm G X Z) (sz : Z.card = 2) :
    Bicritical G X ∨
    ((manyRows G X).card = 1 ∧ ∃ R ∈ manyRows G X, R.card = 3) ∨
    (1 ≤ (manyRows G X).card ∧ (manyRows G X).card ≤ 2 ∧ ∀ R ∈ manyRows G X, R.card = 2) := by
  let C := manyRows G X
  have lo (R) (i : R ∈ C) : 1 ≤ (satellites G X R).card := by
    obtain ⟨⟨a,t,rfl⟩,h⟩ := manyMem.mp i
    have := (f a t h).2.2.2; omega
  have le : (∑ R ∈ C, (satellites G X R).card) ≤ 2 := by
    have d : (↑C : Set (Finset V)).PairwiseDisjoint (satellites G X) := by
      intro R i S j n
      exact disjoint_left.mpr fun _ l k =>
        n (bunchEqual p f i j (mem_union_right _ l) (mem_union_right _ k))
    rw [← card_biUnion d,← sz]
    apply card_le_card
    intro x i
    obtain ⟨R,j,h⟩ := mem_biUnion.mp i
    obtain ⟨⟨a,t,rfl⟩,b⟩ := manyMem.mp j
    exact (f a t b).2.2.1 h
  by_cases e : C.Nonempty
  · right
    have h := (sum_le_sum lo).trans le
    simp at h
    have b := card_pos.mpr e
    by_cases k : ∀ R ∈ C, R.card = 2
    · exact .inr ⟨b,h,k⟩
    push Not at k
    obtain ⟨R,i,u⟩ := k
    obtain ⟨⟨a,t,rfl⟩,r⟩ := manyMem.mp i
    have l := sum_le_sum (s := C.erase (rows G X a)) (fun _ j => lo _ (mem_erase.mp j).2)
    simp [card_erase_of_mem i] at l
    rw [← sum_erase_add _ _ i] at le
    have A := f a t r
    exact .inl ⟨by change C.card = 1; omega,_,i,by omega⟩
  left
  intro a i b j n
  apply (deletableOutside p i j ?_).2
  intro k
  have t := card_le_card (show ({a,b} : Finset V) ⊆ rows G X a from
    insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr k))
  rw [card_pair n] at t
  exact e ⟨_,manyMem.mpr ⟨⟨a,i,rfl⟩,t⟩⟩

end General
