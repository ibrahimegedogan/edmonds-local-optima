module
public import Localization

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

variable {J Y Q D : Finset V} {P C : Edges V}
  {E : Finset V → Finset V} {Bq : Finset V → Edges V}

def LocalSelection (G : Edges V) (J Y Z : Finset V) (M : Edges V) (k : ℕ) :=
  PM G ((J ∪ Y) \ Z) M ∧
  (∀ e ∈ M, Allowed G e → e ⊆ J) ∧
  Score (hub G J Y) J (inside M J) k ∧ k < (inside M J).card

theorem localPocketEdge (m : LocalSelection G J Y Z M k) (d : Disjoint J Y) (c : Q ∈ blocks G Y)
    (i : e ∈ touching M Q) : e ⊆ J ∪ Q ∧ e ∈ touching (forb G) Q := by
  obtain ⟨j,h⟩ := mem_filter.mp i
  obtain ⟨x,l,t⟩ := not_disjoint_iff.mp h
  have y := (memBlocks.mp c).1.1 t
  refine ⟨?_,mem_filter.mpr ⟨mem_filter.mpr ⟨m.1.1.sub j,fun a =>
    disjoint_left.mp d (m.2.1 e j a l) y⟩,h⟩⟩
  intro z u
  rcases mem_union.mp (mem_sdiff.mp (m.1.2.subset (memV.mpr ⟨_,j,u⟩))).1 with b|b
  · exact mem_union_left _ b
  apply mem_union_right
  by_cases a : x = z
  · exact a ▸ t
  have eq : ({x,z} : Finset V) = e := eq_of_subset_of_card_le
    (by simp [insert_subset_iff,l,u]) (by rw [m.1.1.two _ j,card_pair a])
  exact (memBlocks.mp c).1.2 _ t _ b ⟨a,eq.symm ▸ m.1.1.sub j⟩

theorem localPortPattern (m : LocalSelection G J Y Z M k) (d : Disjoint J Y) (c : Q ∈ blocks G Y) :
    Pattern G J Q Z (usedPorts M J Q) := by
  have sub := touchSubset M Q
  have a := m.1.1.part sub
  constructor
  · intro x t
    obtain ⟨u,j⟩ := mem_inter.mp t
    obtain ⟨e,l,h⟩ := memV.mp u
    obtain ⟨y,k,g⟩ := not_disjoint_iff.mp (mem_filter.mp l).2
    have n : x ≠ y := fun r => disjoint_left.mp d (r ▸ j) ((memBlocks.mp c).1.1 g)
    have eq : ({x,y} : Finset V) = e := eq_of_subset_of_card_le
      (by simp [insert_subset_iff,h,k]) (by rw [a.two _ l,card_pair n])
    exact mem_filter.mpr ⟨j,_,g,n,eq.symm ▸ a.sub l⟩
  refine ⟨_,⟨fun _ l => (localPocketEdge m d c l).2,a.two,a.uniq⟩,?_⟩
  ext x
  constructor
  · intro i
    obtain ⟨e,l,h⟩ := memV.mp i
    rcases mem_union.mp ((localPocketEdge m d c l).1 h) with b|b
    · exact mem_union_right _ (mem_inter.mpr ⟨i,b⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨b,(mem_sdiff.mp
      (m.1.2.subset (vmono sub i))).2⟩)
  intro i
  rcases mem_union.mp i with b|b
  · obtain ⟨j,t⟩ := mem_sdiff.mp b
    obtain ⟨e,l,h⟩ := memV.mp (m.1.2.symm.subset
      (mem_sdiff.mpr ⟨mem_union_right _ ((memBlocks.mp c).1.1 j),t⟩))
    exact memV.mpr ⟨_,mem_filter.mpr ⟨l,not_disjoint_iff.mpr ⟨_,h,j⟩⟩,h⟩
  exact (mem_inter.mp b).1

theorem localPortDisjoint (m : LocalSelection G J Y Z M k) (d : Disjoint J Y)
    (i : S ∈ blocks G Y) (j : T ∈ blocks G Y) (n : S ≠ T) :
    Disjoint (usedPorts M J S) (usedPorts M J T) := by
  apply disjoint_left.mpr
  intro x h k
  obtain ⟨e,l,r⟩ := memV.mp (mem_inter.mp h).1
  obtain ⟨f,u,v⟩ := memV.mp (mem_inter.mp k).1
  have eq := m.1.1.uniq (touchSubset _ _ l) (touchSubset _ _ u) r v
  subst f
  obtain ⟨y,a,b⟩ := not_disjoint_iff.mp (mem_filter.mp u).2
  have yS := (mem_union.mp ((localPocketEdge m d i l).1 a)).resolve_left
    (fun t => disjoint_left.mp d t ((memBlocks.mp j).1.1 b))
  exact n (blockEqual (memBlocks.mp i) (memBlocks.mp j) yS b)

theorem localPortCover (m : LocalSelection G J Y Z M k) (d : Disjoint J Y) :
    (J \ Z) = verts (inside M J) ∪ (blocks G Y).biUnion (usedPorts M J) ∧
    Disjoint (verts (inside M J)) ((blocks G Y).biUnion (usedPorts M J)) := by
  have one (x) (h : x ∈ (blocks G Y).biUnion (usedPorts M J)) :
      x ∈ J \ Z ∧ x ∉ verts (inside M J) := by
    obtain ⟨Q,c,t⟩ := mem_biUnion.mp h
    obtain ⟨a,b⟩ := mem_inter.mp t
    refine ⟨mem_sdiff.mpr ⟨b,(mem_sdiff.mp (m.1.2.subset (vmono (touchSubset _ _) a))).2⟩,?_⟩
    intro l
    obtain ⟨e,i,j⟩ := memV.mp a
    obtain ⟨f,u,v⟩ := memV.mp l
    obtain ⟨y,h,k⟩ := not_disjoint_iff.mp (mem_filter.mp i).2
    have eq := m.1.1.uniq (touchSubset _ _ i) (mem_filter.mp u).1 j v
    exact disjoint_left.mp d ((mem_filter.mp u).2 (eq ▸ h)) ((memBlocks.mp c).1.1 k)
  refine ⟨?_,disjoint_left.mpr fun _ i j => (one _ j).2 i⟩
  ext x
  constructor
  · intro a
    obtain ⟨h,k⟩ := mem_sdiff.mp a
    obtain ⟨e,i,j⟩ := memV.mp (m.1.2.symm.subset (mem_sdiff.mpr ⟨mem_union_left _ h,k⟩))
    by_cases s : e ⊆ J
    · exact mem_union_left _ (memV.mpr ⟨_,mem_filter.mpr ⟨i,s⟩,j⟩)
    obtain ⟨y,u,n⟩ := not_subset.mp s
    have v := (mem_union.mp (mem_sdiff.mp (m.1.2.subset (memV.mpr ⟨_,i,u⟩))).1).resolve_left n
    obtain ⟨Q,c,t⟩ := blockExists G v
    exact mem_union_right _ (mem_biUnion.mpr ⟨Q,c,mem_inter.mpr ⟨memV.mpr
      ⟨_,mem_filter.mpr ⟨i,not_disjoint_iff.mpr ⟨_,u,t⟩⟩,j⟩,h⟩⟩)
  intro h
  rcases mem_union.mp h with a|a
  · exact mem_sdiff.mpr ⟨insideVerts _ _ a,(mem_sdiff.mp
      (m.1.2.subset (vmono (filter_subset _ _) a))).2⟩
  exact (one _ a).1


theorem projectLocal (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X))
    (h : Exterior G X J Y) (z : Z ⊆ J ∪ Y) (two : Z.card = 2) (m : LocalSelection G J Y Z M k) :
    ∃ E W Bq, Special G J Y Z E ∧ PM (hub G J Y) (J \ exposed G J Y Z E) W ∧
      Score (hub G J Y) J W k ∧ Allocation G J Y Z E W Bq := by
  let C := blocks G Y
  let A := inside M J
  let D := usedPorts M J
  have d : Disjoint J Y := disjoint_sdiff.mono_right h.sub
  have pat (Q) (i : Q ∈ C) := localPortPattern m d i
  have part (Q) (i : Q ∈ C) := patternPair (pat Q i) (pocketReach h.pm h.reach i).1
    (d.mono_right (memBlocks.mp i).1.1)
  choose! E sub Bq pm le using part
  let T (Q) := D Q \ E Q
  let I := exposed G J Y Z E
  let W := A ∪ C.biUnion Bq
  have es (Q) (i : Q ∈ C) : E Q ⊆ D Q := sub Q i
  have ds (Q) (i : Q ∈ C) : D Q ⊆ J := (pat Q i).1.trans (filter_subset _ _)
  have de (Q) (i : Q ∈ C) (S) (j : S ∈ C) (n : Q ≠ S) :=
    ((localPortDisjoint m d i j n).mono_left (es Q i)).mono_right (es S j)
  have step (Q) (i : Q ∈ C) : PM (hub G J Y) (T Q) (Bq Q) :=
    ⟨(pm Q i).1.mono (cliqueSub i),(pm Q i).2⟩
  have f := mergeOn C T Bq step (fun _ i _ j n =>
    ((localPortDisjoint m d i j n).mono_left sdiff_subset).mono_right sdiff_subset)
  obtain ⟨cover,dis⟩ := localPortCover m d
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
    exact disjoint_left.mp (localPortDisjoint m d a s k) (mem_sdiff.mp b).1 (es S s t)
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
    have ub := m.2.2.1 W w'
    rw [inter_eq_right.mpr (show inside M J ⊆ W from subset_union_left)] at ub
    exact (m.2.2.2.not_ge ub).elim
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
    intro F p
    refine (card_le_card ?_).trans (m.2.2.1 F p)
    intro e i
    obtain ⟨a,b⟩ := mem_inter.mp i
    exact mem_inter.mpr ⟨a,keep _ b _ p a⟩
  refine ⟨fun Q i _ j => mem_union_right _ (mem_biUnion.mpr ⟨_,i,j⟩),?_,?_,?_⟩
  · intro Q i
    rw [(pm Q i).2,union_sdiff_of_subset (es Q i)]
    exact pat Q i
  · intro Q i S j n
    apply disjointEdges (pm Q i).1
    rw [(step Q i).2,(step S j).2]
    exact ((localPortDisjoint m d i j n).mono_left sdiff_subset).mono_right sdiff_subset
  intro e i
  exact (insidePart m.1.1 J).sub ((mem_union.mp (mem_sdiff.mp i).1).resolve_right (mem_sdiff.mp i).2)


theorem pricedAllocation (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X))
    (h : Exterior G X J Y) (s : Special G J Y Z E)
    (m : PM (hub G J Y) (J \ exposed G J Y Z E) W)
    (ok : Score (hub G J Y) J W k) (r : Allocation G J Y Z E W Bq) :
    (∀ Q ∈ blocks G Y, (portSet G J Q).card ≤ 3*k+2 ∧ (Bq Q).card ≤ 1) ∧
    SeparateClasses G J Y Z E ∧ PM (eligible G J Y Z E) (J \ exposed G J Y Z E) W ∧
    (must G J Y Z E).card ≤ gain (reward (prize G J Y Z E)) W := by
  let C := blocks G Y
  let O := must G J Y Z E
  have cls (Q) (i : Q ∈ C) (e) (j : e ∈ Bq Q) : e ⊆ portSet G J Q :=
    fun _ l => (r.pattern _ i).1 (mem_union_right _ (memV.mpr ⟨_,j,l⟩))
  have uniq (Q) (i : Q ∈ C) : (Bq Q).card ≤ 1 := by
    apply card_le_one.mpr
    intro e j f k
    exact portPairUnique v c h s m i (r.sub Q i j) (r.sub Q i k) (cls Q i _ j) (cls Q i _ k)
  have menu' (Q) (i : Q ∈ C) (e) (j : e ∈ Bq Q) : e ∈ menu G J Z E Q := by
    have eq : Bq Q = {e} := eq_singleton_iff_unique_mem.mpr
      ⟨j,fun f l => card_le_one.mp (uniq Q i) f l e j⟩
    have p := r.pattern Q i
    rw [eq,show verts ({e} : Edges V) = e by simp [verts]] at p
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨cls Q i _ j,m.1.two _ (r.sub _ i j)⟩,p⟩
  have ne (Q) (i : Q ∈ O) : (Bq Q).Nonempty := by
    by_contra n
    have p := r.pattern Q (mem_filter.mp i).1
    rw [not_nonempty_iff_eq_empty.mp n,show verts (∅ : Edges V) = ∅ by simp [verts],union_empty] at p
    exact (mem_filter.mp i).2 p
  choose e be using ne
  have b (Q) (i : Q ∈ O) := r.sub Q (mem_filter.mp i).1 (be _ i)
  have inj (Q) (i : Q ∈ O) (T) (j : T ∈ O) (l : e _ i = e _ j) : Q = T :=
    by_contra fun n => disjoint_left.mp (r.separate Q (mem_filter.mp i).1 T (mem_filter.mp j).1 n)
      (be _ i) (l.symm ▸ be _ j)
  refine ⟨fun Q i => ⟨?_,uniq Q i⟩,?_,⟨⟨?_,m.1.two,m.1.uniq⟩,m.2⟩,?_⟩
  · exact activePorts v c h i m s.two ok
  · intro Q i T j x a y t l
    have yv := (mem_filter.mp a).1
    apply inj Q i T j
    apply oneClassPair (filledElementary v c h) m s.sub s.two yv (b _ i) (b _ j)
    · exact (cls _ (mem_filter.mp i).1 _ (be _ i)).trans (coveredPorts v c h (mem_filter.mp i).1 a)
    have z := (cls _ (mem_filter.mp j).1 _ (be _ j)).trans (coveredPorts v c h (mem_filter.mp j).1 t)
    rw [sameRows (filledElementary v c h) yv l] at z
    exact z
  · intro f j
    by_cases a : f ∈ C.biUnion Bq
    · obtain ⟨Q,i,k⟩ := mem_biUnion.mp a
      exact mem_union_right _ (mem_biUnion.mpr ⟨Q,i,menu' Q i _ k⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨r.actual (mem_sdiff.mpr ⟨j,a⟩),fun _ l =>
      (mem_sdiff.mp (m.2.subset (memV.mpr ⟨_,j,l⟩))).1⟩)
  rw [rewardCount,← card_attach (s := must G J Y Z E)]
  apply card_le_card_of_injOn (fun i => e i.val i.2)
  · intro i _
    exact mem_inter.mpr ⟨b _ i.2,mem_biUnion.mpr ⟨_,i.2,menu' _ (mem_filter.mp i.2).1 _ (be _ i.2)⟩⟩
  exact fun i _ j _ l => Subtype.ext (inj _ i.2 _ j.2 l)




def PricedTest (G : Edges V) (J Y Z : Finset V) (k : ℕ) :=
  (∀ Q ∈ blocks G Y, (portSet G J Q).card ≤ 3*k+2) ∧
  ∃ E x y, Special G J Y Z E ∧ SeparateClasses G J Y Z E ∧ exposed G J Y Z E = {x,y} ∧
    ChainTest (hub G J Y) (eligible G J Y Z E) J x y k
      (reward (prize G J Y Z E)) (must G J Y Z E).card

theorem pricedForward (base : SplitFreeCase V k) (g : Simple G) (v : verts G ⊆ X)
    (c : J ∈ blocks (supported G) (Cset G X)) (h : Exterior G X J Y)
    (z : Z ⊆ J ∪ Y) (two : Z.card = 2) (m : LocalSelection G J Y Z M k) :
    PricedTest G J Y Z k := by
  obtain ⟨E,W,B,s,p,ok,r⟩ := projectLocal v c h z two m
  obtain ⟨sizes,cl,sel,t⟩ := pricedAllocation v c h s p ok r
  obtain ⟨x,y,d,eq⟩ := card_eq_two.mp s.two
  have sub := s.sub
  rw [eq] at sub sel
  refine ⟨fun Q i => (sizes _ i).1,E,x,y,s,cl,eq,?_⟩
  exact (elementaryTest base (filledSimple g J (blocks G Y)) (insideVerts _ _)
    (filledElementary v c h) (sub (mem_insert_self _ _)) (sub (by simp)) d
    (eligibleSub _ _ _ _ _) _ _).mpr ⟨W,sel,ok,t⟩

theorem pricedBackward (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X))
    (h : Exterior G X J Y) (z : Z ⊆ J ∪ Y) (two : Z.card = 2) (t : PricedTest G J Y Z k) :
    ∃ M, PM G ((J ∪ Y) \ Z) M ∧ best G (nu G) M ≤ k := by
  obtain ⟨_,E,x,y,s,_,eq,l⟩ := t
  obtain ⟨W,m,ok,target⟩ := chainSound l
  rw [← eq] at m
  obtain ⟨B,r,_⟩ := rewardAllocation v c h s m target
  have mw : PM (hub G J Y) (J \ exposed G J Y Z E) W :=
    ⟨m.1.mono (eligibleSub _ _ _ _ _),m.2⟩
  obtain ⟨M,p,q⟩ := liftAllocation (disjoint_sdiff.mono_right h.sub) z two s mw r
  refine ⟨_,p,bestLe ?_⟩
  intro F f a
  have max : MaxM G F := ⟨f,a⟩
  refine (card_le_card ?_).trans (ok _ ((filledPM v c h).mpr (ordinaryPM v c max)))
  intro e i
  obtain ⟨u,j⟩ := mem_inter.mp i
  have ew := q e j ⟨_,max,u⟩
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨u,fun _ b =>
    (mem_sdiff.mp (mw.2.subset (memV.mpr ⟨_,ew,b⟩))).1⟩,ew⟩

end C3
