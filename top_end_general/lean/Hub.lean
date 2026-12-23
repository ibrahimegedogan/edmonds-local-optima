module
public import PortCliques

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {J Y Q D : Finset V} {P C : Edges V}

theorem extendSaturated (_v : verts G ⊆ X) (_s : J ⊆ X)
    (full : ∀ F, MaxM G F → PM G J (inside F J)) (p : PM G J M) :
    ∃ F, MaxM G F ∧ M ⊆ F := by
  obtain ⟨F,f⟩ := maximum G
  have q := full F f
  have sub : inside F J ⊆ F := filter_subset _ _
  have d : Disjoint (verts (F \ inside F J)) (verts M) := by
    rw [complementVerts f.toMatch sub,q.2,p.2]; exact sdiff_disjoint
  have a := f.part (show F \ inside F J ⊆ F from sdiff_subset)
  refine ⟨_,⟨a.merge p.1 d,?_⟩,subset_union_right⟩
  rw [card_union_of_disjoint (disjointEdges a d),card_sdiff_of_subset sub,
    (pmMax p).size,← (pmMax q).size,Nat.sub_add_cancel (card_le_card sub),f.size]

theorem exteriorFull (h : Exterior G X J Y) (m : MaxM G M) :
    PM G (J ∪ Y) (inside M (J ∪ Y)) := by
  have b := h.bound M m.toMatch
  rw [card_sdiff_of_subset (show inside M (J ∪ Y) ⊆ M from filter_subset _ _),m.size] at b
  have t := insidePart m.toMatch (J ∪ Y)
  exact ⟨t,eq_of_subset_of_card_le (insideVerts _ _) (by rw [t.count]; omega)⟩

theorem hubClosed (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X))
    (h : Exterior G X J Y) (p : PM G (J ∪ Y) F) : boundary F J = ∅ := by
  obtain ⟨M,m,a⟩ := extendSaturated v (union_subset (ordinaryClosed v c).1 (h.sub.trans sdiff_subset))
    (fun _ t => exteriorFull h t) p
  have e := closedMax v (ordinaryClosed v c) m
  exact eq_empty_iff_forall_notMem.mpr fun _ i => (eq_empty_iff_forall_notMem.mp e _)
    (filter_subset_filter (crosses J) a i)

theorem fillSub (G : Edges V) (J : Finset V) (C : Edges V) :
    inside G J ⊆ filled G J C := filter_subset_filter _ subset_union_left

theorem filledPM (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X))
    (h : Exterior G X J Y) :
    PM (filled G J (blocks G Y)) J M ↔ PM G J M := by
  constructor
  · intro m
    apply removePockets (ordinaryElementary v c) (disjoint_sdiff.mono_right h.sub) h.pm h.reach
      (Subset.refl _) (Subset.refl G) _ ⟨m.1.mono (filter_subset _ _),m.2⟩
    rw [blockUnion]
    exact fun _ t => ⟨hubClosed v c h t,(insidePart t.1 J).sub⟩
  exact fun m => ⟨(pmMax m).toMatch.mono (fillSub _ _ _),m.2⟩

theorem filledElementary (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X))
    (h : Exterior G X J Y) : Elementary (filled G J (blocks G Y)) J := by
  obtain ⟨⟨M,m⟩,conn⟩ := ordinaryElementary v c
  refine ⟨⟨_,(filledPM v c h).mpr m⟩,conn.1,?_⟩
  intro U r ne
  apply conn.2 _ ⟨r.1,?_⟩ ne
  intro a i b j t
  obtain ⟨N,n,l⟩ := (mem_filter.mp t.2).2
  exact r.2 _ i _ j ⟨t.1,allowedPM ((filledPM v c h).mpr (maxPM n ⟨_,m⟩)) l⟩

theorem filledSimple (g : Simple G) (J : Finset V) (C : Edges V) : Simple (filled G J C) := by
  intro e i
  rcases mem_union.mp (mem_filter.mp i).1 with q|q
  · exact g _ q
  obtain ⟨_,_,l⟩ := mem_biUnion.mp q
  exact (mem_powersetCard.mp l).2

theorem portClique (i : Q ∈ C) (p : a ∈ portSet G J Q) (q : b ∈ portSet G J Q)
    (n : a ≠ b) : adj (filled G J C) a b := by
  have s : ({a,b} : Finset V) ⊆ portSet G J Q := by simp [insert_subset_iff,p,q]
  exact ⟨n,mem_filter.mpr ⟨mem_union_right _ (mem_biUnion.mpr
    ⟨_,i,mem_powersetCard.mpr ⟨s,card_pair n⟩⟩),s.trans (filter_subset _ _)⟩⟩

theorem coveredPorts (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X))
    (h : Exterior G X J Y) (i : Q ∈ blocks G Y) (p : a ∈ portSet G J Q) :
    portSet G J Q ⊆ rows (filled G J (blocks G Y)) J a := by
  have d : Disjoint J Y := disjoint_sdiff.mono_right h.sub
  let W := J ∪ (Y \ Q)
  have eq : W ∪ Q = J ∪ Y := by
    rw [show W = J ∪ (Y \ Q) from rfl,union_assoc,sdiff_union_of_subset (memBlocks.mp i).1.1]
  have dj : Disjoint W Q := disjoint_union_left.mpr
    ⟨d.mono_right (memBlocks.mp i).1.1,sdiff_disjoint⟩
  have s : J ⊆ W := subset_union_left
  obtain ⟨N,n⟩ := h.pm
  have r : HasPM G (W \ J) := by
    rw [show W \ J = Y \ Q by ext; simp [W]; have := disjoint_left.mp d; grind]
    exact pmClosed n (closedRest (memBlocks.mp i).1)
  obtain ⟨q,u⟩ := pocketReach h.pm h.reach i
  have sub := onePortClass (ordinaryElementary v c) s (Subset.refl G) r dj q
    (memBlocks.mp i).2 u (by rw [eq]; exact fun _ m => hubClosed v c h m) p
  have m := (liftAllowed (ordinaryElementary v c) s (Subset.refl G) r).1
  intro b j
  have aj := (mem_filter.mp p).1
  have bj := (mem_filter.mp j).1
  apply (onComponent (filledElementary v c h).1 (filledElementary v c h).2 (Subset.refl _) aj bj).mp
  by_cases ne : a = b
  · exact .inl ne
  right
  rintro ⟨F,f⟩
  have pm := (filledPM v c h).mp (pmInsert (portClique i p j ne) aj bj f)
  have t : PM G (J \ {a,b}) F := ⟨pm.1.part (subset_insert _ _),f.2⟩
  obtain ⟨A,l⟩ := r
  have z := joinPM t l ((disjoint_sdiff.mono_left sdiff_subset))
  rw [show (J \ {a,b}) ∪ (W \ J) = W \ {a,b} by ext; simp; grind] at z
  exact ((barrierPair m (rowBarrier m (s aj)) (mem_insert_self _ _) (sub j)).resolve_left ne)
    ⟨_,z⟩

theorem addedPairForbidden (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X))
    (h : Exterior G X J Y) (i : Q ∈ blocks G Y) (eQ : e ∈ clique (portSet G J Q))
    (m : PM (filled G J (blocks G Y)) J M) : e ∉ M := by
  obtain ⟨s,k⟩ := mem_powersetCard.mp eQ
  obtain ⟨a,b,n,rfl⟩ := card_eq_two.mp k
  have p := s (mem_insert_self _ _)
  have q := s (show b ∈ ({a,b} : Finset V) by simp)
  have t := filledElementary v c h
  intro j
  exact ((elementaryAllowed t (mem_filter.mp p).1 (mem_filter.mp q).1 (portClique i p q n)).mp
    ⟨n,allowedPM m j⟩) (coveredPorts v c h i p q)

end General
