module
public import StripGraph
public import ShortChanges

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {R D Q Y : Finset V} {C P : Edges V}

def BarrierFamily (G : Edges V) (X R : Finset V) (C : Edges V) :=
  R ⊆ X ∧ C ⊆ oddBlocks G (X \ R) ∧ C.card = R.card ∧
    (∀ Q ∈ C, FC G Q) ∧ R.Nonempty

theorem oddBudget (p : HasPM G X) (r : R ⊆ X) : (oddBlocks G (X \ R)).card ≤ R.card := by
  obtain ⟨F,f⟩ := p
  have t := f.1.count
  rw [f.2,(pmMax f).size] at t
  exact (tutteUpper (G := G) r).trans (by omega)

theorem fullFromNumber (s : X.card ≤ 2 * nu (inside G X)) : HasPM G X := by
  obtain ⟨M,m⟩ := maximum (inside G X)
  obtain ⟨p,t⟩ := insideIff.mp m.toMatch
  exact ⟨_,p,eq_of_subset_of_card_le t (by rw [p.count,m.size]; exact s)⟩

theorem blockChange (q : Q ∈ oddBlocks G S) (t : Q ⊆ T)
    (no : ∀ x ∈ Q, ∀ y ∈ T, adj G x y → y ∈ S) : Q ∈ oddBlocks G T := by
  obtain ⟨l,b⟩ := mem_filter.mp q
  obtain ⟨a,c⟩ := memBlocks.mp l
  exact mem_filter.mpr ⟨memBlocks.mpr ⟨⟨t,fun _ i _ j e => a.2 _ i _ (no _ i _ j e) e⟩,c⟩,b⟩

theorem oddClosed (q : Q ∈ oddBlocks G S) : Closed G S Q :=
  (memBlocks.mp (mem_filter.mp q).1).1

theorem familyRest (p : HasPM G X) (w : BarrierFamily G X R C) :
    HasPM G (X \ (R ∪ verts C)) := by
  let Y := X \ (R ∪ verts C)
  have a : verts C ⊆ X \ R := by
    intro x i
    obtain ⟨Q,q,l⟩ := memV.mp i
    exact (oddClosed (w.2.1 q)).1 l
  have valid (S) (s : S ⊆ Y) :
      C ∪ oddBlocks G (Y \ S) ⊆ oddBlocks G (X \ (R ∪ S)) := by
    intro Q i
    rcases mem_union.mp i with b|b
    · apply blockChange (w.2.1 b)
      · intro x l
        have t : x ∈ verts C := memV.mpr ⟨_,b,l⟩
        have := a t
        unfold Y at *
        simp only [mem_union,mem_sdiff] at *
        grind
      exact fun _ _ _ t _ => mem_sdiff.mpr ⟨(mem_sdiff.mp t).1,
        fun r => (mem_sdiff.mp t).2 (mem_union_left _ r)⟩
    apply blockChange b
    · exact (oddClosed b).1.trans (by unfold Y; intro x; simp; tauto)
    intro x j y h e
    obtain ⟨u,v⟩ := mem_sdiff.mp h
    have z : y ∉ verts C := by
      intro k
      obtain ⟨D,d,l⟩ := memV.mp k
      have r := (mem_sdiff.mp ((oddClosed b).1 j)).1
      have m : x ∈ X \ R := by unfold Y at r; simp at *; tauto
      exact (mem_sdiff.mp r).2 (mem_union_right _ (memV.mpr ⟨_,d,
        (oddClosed (w.2.1 d)).2 _ l _ m (adjSym e)⟩))
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨u,by simp at v ⊢; tauto⟩,
      fun r => v (mem_union_right _ r)⟩
  apply fullFromNumber
  have zero : Y.card - 2 * nu (inside G Y) ≤ 0 := by
    rw [← tutteBerge]
    apply Finset.sup_le
    intro S i
    have s := mem_powerset.mp i
    have t := (card_le_card (valid S s)).trans (oddBudget p
      (union_subset w.1 (s.trans sdiff_subset)))
    have d : Disjoint C (oddBlocks G (Y \ S)) := by
      apply disjoint_left.mpr
      intro Q a b
      obtain ⟨x,j⟩ := (w.2.2.2.1 Q a).1
      exact (mem_sdiff.mp (mem_sdiff.mp ((oddClosed b).1 j)).1).2
        (mem_union_right _ (memV.mpr ⟨_,a,j⟩))
    rw [card_union_of_disjoint d,w.2.2.1] at t
    have := card_union_le R S
    omega
  exact Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero zero)

theorem seedFamily (p : HasPM G X) (i : x ∈ X)
    (no : ¬HasPM G (X \ {x,y})) :
    ∃ R C, BarrierFamily G X R C ∧ x ∉ verts C ∧ y ∉ verts C := by
  let T := X.erase x
  let C := blocks G (Dset G T)
  let B := Bset G T
  have s : B ⊆ T := fun _ a => (mem_inter.mp (mem_sdiff.mp a).1).2
  have ex : x ∉ B := fun a => notMem_erase _ _ (s a)
  have sz : T.card = 2 * nu (inside G T)+1 := by
    obtain ⟨M,m⟩ := p
    obtain ⟨y,u,b,r⟩ := peelPM m i
    have eq : X \ {x,y} = T.erase y := by ext; simp [T]; tauto
    rw [eq] at r
    have yt : y ∈ T := mem_erase.mpr ⟨Ne.symm b.1,u⟩
    have t := r.1.count
    rw [r.2,card_erase_of_mem yt,(nearMax r yt).size] at t
    have := card_pos.mpr (show T.Nonempty from ⟨_,yt⟩)
    omega
  have cv : verts C = Dset G T := blockUnion _ _
  refine ⟨insert x B,C,⟨insert_subset i (s.trans (erase_subset _ _)),?_,?_,
    fun _ a => gallaiFC (memBlocks.mp a),⟨_,mem_insert_self _ _⟩⟩,?_,?_⟩
  · rw [show X \ insert x B = T \ B by ext; simp [T]; tauto]
    exact blocksAtB _ _
  · rw [card_insert_of_notMem ex]
    have h : C.card = T.card - 2*nu (inside G T) + B.card := gallaiCount _ _
    omega
  · rw [cv]
    exact fun t => notMem_erase _ _ (mem_filter.mp t).1
  rw [cv]
  intro h
  obtain ⟨a,M,m,n⟩ := mem_filter.mp h
  obtain ⟨l,b⟩ := insideIff.mp m.toMatch
  apply no
  rw [show X \ {x,y} = T.erase y by ext; simp [T]; tauto]
  exact ⟨_,l,eq_of_subset_of_card_le (subset_erase.mpr ⟨b,n⟩)
    (by rw [l.count,m.size,card_erase_of_mem a]; omega)⟩

end C3
