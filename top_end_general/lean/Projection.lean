module
public import PocketPatterns

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {J Y Q Z D : Finset V} {P H C W : Edges V}
  {E : Finset V → Finset V} {Bq : Finset V → Edges V}

theorem mergeOn {I : Type} (D : Finset I) (P : I → Finset V) (L : I → Edges V)
    (pm : ∀ i ∈ D, PM G (P i) (L i))
    (dis : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (P i) (P j)) :
    PM G (D.biUnion P) (D.biUnion L) := by
  induction D using Finset.induction_on with
  | empty => simp [PM,blank,verts]
  | @insert i D n ih =>
    rw [biUnion_insert,biUnion_insert]
    apply joinPM (pm i (mem_insert_self _ _)) (ih
      (fun _ t => pm _ (mem_insert_of_mem t))
      (fun _ r _ t => dis _ (mem_insert_of_mem r) _ (mem_insert_of_mem t)))
    apply disjoint_left.mpr
    intro x a h
    obtain ⟨j,b,c⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (dis i (mem_insert_self _ _) j (mem_insert_of_mem b)
      (fun q => n (q ▸ b))) a c

theorem cliqueSub (i : Q ∈ blocks G Y) : clique (portSet G J Q) ⊆ hub G J Y := by
  intro e h
  exact mem_filter.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨Q,i,h⟩),
    (mem_powersetCard.mp h).1.trans (filter_subset _ _)⟩

theorem notPerfect (_v : verts G ⊆ X) (_c : J ∈ blocks (supported G) (Cset G X))
    (_h : Exterior G X J Y) (m : RealInside G J Y Z M)
    (p : PM (hub G J Y) J F) (sub : inside M J ⊆ F) : False := by
  have k := scoreIff.mp m.2.2.1 F p
  rw [inter_eq_right.mpr sub] at k
  have := (card_le_card (filter_subset (Allowed G) (inside M J))).trans k
  have := m.2.2.2
  omega

def exposed (G : Edges V) (J Y Z : Finset V) (E : Finset V → Finset V) :=
  (J ∩ Z) ∪ (blocks G Y).biUnion E

structure Special (G : Edges V) (J Y Z : Finset V) (E : Finset V → Finset V) : Prop where
  sub : exposed G J Y Z E ⊆ J
  two : (exposed G J Y Z E).card = 2
  holes : ∀ Q ∈ blocks G Y, (E Q).card = (Z ∩ Q).card
  dis : ∀ Q ∈ blocks G Y, ∀ S ∈ blocks G Y, Q ≠ S → Disjoint (E Q) (E S)

structure Allocation (G : Edges V) (J Y Z : Finset V) (E : Finset V → Finset V)
    (W : Edges V) (Bq : Finset V → Edges V) : Prop where
  sub : ∀ Q ∈ blocks G Y, Bq Q ⊆ W
  pattern : ∀ Q ∈ blocks G Y, Pattern G J Q Z (E Q ∪ verts (Bq Q))
  separate : ∀ Q ∈ blocks G Y, ∀ S ∈ blocks G Y, Q ≠ S → Disjoint (Bq Q) (Bq S)
  actual : W \ (blocks G Y).biUnion Bq ⊆ G

theorem projectPatterns (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X))
    (h : Exterior G X J Y) (z : Z ⊆ J ∪ Y) (two : Z.card = 2) (m : RealInside G J Y Z M) :
    ∃ E W Bq, Special G J Y Z E ∧ PM (hub G J Y) (J \ exposed G J Y Z E) W ∧
      ScoreOne (hub G J Y) J W ∧ Allocation G J Y Z E W Bq := by
  let C := blocks G Y
  let A := inside M J
  let D := usedPorts M J
  have d : Disjoint J Y := disjoint_sdiff.mono_right h.sub
  have pat (Q) (i : Q ∈ C) := portPattern m d i
  have part (Q) (i : Q ∈ C) := patternPair (pat Q i) (pocketReach h.pm h.reach i).1
    (d.mono_right (memBlocks.mp i).1.1)
  choose! E sub Bq pm le using part
  let T (Q) := D Q \ E Q
  let I := exposed G J Y Z E
  let W := A ∪ C.biUnion Bq
  have es (Q) (i : Q ∈ C) : E Q ⊆ D Q := sub Q i
  have ds (Q) (i : Q ∈ C) : D Q ⊆ J := (pat Q i).1.trans (filter_subset _ _)
  have de (Q) (i : Q ∈ C) (S) (j : S ∈ C) (n : Q ≠ S) :=
    ((portDisjoint m d i j n).mono_left (es Q i)).mono_right (es S j)
  have step (Q) (i : Q ∈ C) : PM (hub G J Y) (T Q) (Bq Q) :=
    ⟨(pm Q i).1.mono (cliqueSub i),(pm Q i).2⟩
  have f := mergeOn C T Bq step (fun _ i _ j n =>
    ((portDisjoint m d i j n).mono_left sdiff_subset).mono_right sdiff_subset)
  obtain ⟨cover,dis⟩ := portCover m d
  change J \ Z = verts A ∪ C.biUnion D at cover
  change Disjoint (verts A) (C.biUnion D) at dis
  have eu : C.biUnion E ⊆ C.biUnion D := biUnion_mono fun Q i => es Q i
  have ts : C.biUnion T ⊆ C.biUnion D := biUnion_mono fun _ _ => sdiff_subset
  have td : Disjoint (C.biUnion T) (C.biUnion E) := by
    apply disjoint_left.mpr
    intro x i j
    obtain ⟨Q,a,b⟩ := mem_biUnion.mp i
    obtain ⟨S,s,t⟩ := mem_biUnion.mp j
    by_cases k : Q = S
    · subst S; exact (mem_sdiff.mp b).2 t
    exact disjoint_left.mp (portDisjoint m d a s k) (mem_sdiff.mp b).1 (es S s t)
  have ed : C.biUnion D ⊆ C.biUnion T ∪ C.biUnion E := by
    intro x j
    obtain ⟨Q,i,t⟩ := mem_biUnion.mp j
    by_cases a : x ∈ E Q
    · exact mem_union_right _ (mem_biUnion.mpr ⟨Q,i,a⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨Q,i,mem_sdiff.mpr ⟨t,a⟩⟩)
  have is : I ⊆ J := union_subset inter_subset_left (eu.trans (subset_union_right.trans
    (cover.symm.subset.trans sdiff_subset)))
  have eq : verts A ∪ C.biUnion T = J \ I := by
    have a := disjoint_left.mp td
    have b := disjoint_left.mp dis
    change _ = J \ ((J ∩ Z) ∪ C.biUnion E)
    ext x
    have p : x ∈ J \ Z ↔ x ∈ verts A ∪ C.biUnion D := by rw [cover]
    simp only [mem_union,mem_sdiff,mem_inter] at p ⊢
    grind
  have aw : PM (hub G J Y) (verts A) A :=
    ⟨(show Match (inside G J) A from insideIff.mpr
      ⟨insidePart m.1.1 J,insideVerts _ _⟩).mono (fillSub _ _ _),rfl⟩
  have w := joinPM aw f (dis.mono_right ts)
  rw [eq] at w
  have w' : PM (hub G J Y) (J \ I) W := w
  have lo : 2 ≤ I.card := by
    have ev := pmEven (filledElementary v c h).1
    have a := w'.1.count
    rw [w'.2,card_sdiff_of_subset is] at a
    have b := card_le_card is
    by_contra! k
    have zero := card_eq_zero.mp (by omega : I.card = 0)
    rw [zero,sdiff_empty] at w'
    exact notPerfect v c h m w' subset_union_left
  have total : (J ∩ Z).card + (Z ∩ Y).card = 2 := by
    have e : J ∩ Z ∪ Z ∩ Y = Z := by ext; simp; grind
    rw [← card_union_of_disjoint ((d.mono_left inter_subset_left).mono_right inter_subset_right),e,two]
  have hi := card_union_le (J ∩ Z) (C.biUnion E)
  change I.card ≤ _ at hi
  rw [card_biUnion (show (↑C : Set (Finset V)).PairwiseDisjoint E from
    fun _ i _ j => de _ i _ j)] at hi
  have bound := sum_le_sum le
  have b : ∑ Q ∈ C, (Z ∩ Q).card = (Z ∩ Y).card := columnPartition G Y Z
  have exact' := (sum_eq_sum_iff_of_le le).mp (by omega)
  refine ⟨E,W,Bq,⟨is,by change I.card = 2; omega,exact',de⟩,w',?_,?_⟩
  · have keep (e) (i : e ∈ W) (F) (p : PM (hub G J Y) J F) (t : e ∈ F) : e ∈ A := by
      rcases mem_union.mp i with u|u
      · exact u
      obtain ⟨Q,j,k⟩ := mem_biUnion.mp u
      exact (addedPairForbidden v c h j ((pm Q j).1.sub k) p t).elim
    rintro e i f j ⟨F,p,r,l⟩
    exact m.2.2.1 _ (keep e i F p r) _ (keep f j F p l) ⟨_,p,r,l⟩
  refine ⟨fun Q i _ j => mem_union_right _ (mem_biUnion.mpr ⟨_,i,j⟩),?_,?_,?_⟩
  · intro Q i
    rw [(pm Q i).2,union_sdiff_of_subset (es Q i)]
    exact pat Q i
  · intro Q i S j n
    apply disjointEdges (pm Q i).1
    rw [(step Q i).2,(step S j).2]
    exact ((portDisjoint m d i j n).mono_left sdiff_subset).mono_right sdiff_subset
  intro e i
  exact (insidePart m.1.1 J).sub ((mem_union.mp (mem_sdiff.mp i).1).resolve_right (mem_sdiff.mp i).2)

end General
