module
public import Rewards

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {J Y Q Z D : Finset V} {P H C W : Edges V}
  {E : Finset V → Finset V} {Bq : Finset V → Edges V}

theorem specialDisjoint (d : Disjoint J Y) (z : Z ⊆ J ∪ Y) (two : Z.card = 2)
    (s : Special G J Y Z E) : Disjoint (J ∩ Z) ((blocks G Y).biUnion E) := by
  have eq := card_union_add_card_inter (J ∩ Z) ((blocks G Y).biUnion E)
  rw [card_biUnion (show (↑(blocks G Y) : Set (Finset V)).PairwiseDisjoint E from
    fun _ i _ j => s.dis _ i _ j),sum_congr rfl s.holes,columnPartition] at eq
  have t := s.two
  unfold exposed at t
  have total : (J ∩ Z).card + (Z ∩ Y).card = 2 := by
    have e : J ∩ Z ∪ Z ∩ Y = Z := by ext; simp; grind
    rw [← card_union_of_disjoint ((d.mono_left inter_subset_left).mono_right inter_subset_right),e,two]
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

theorem liftAllocation (d : Disjoint J Y) (z : Z ⊆ J ∪ Y) (two : Z.card = 2)
    (s : Special G J Y Z E) (m : PM (hub G J Y) (J \ exposed G J Y Z E) W)
    (r : Allocation G J Y Z E W Bq) :
    ∃ M, PM G ((J ∪ Y) \ Z) M ∧ ∀ e ∈ M, Allowed G e → e ∈ W := by
  let C := blocks G Y
  let I := C.biUnion E
  let B := C.biUnion Bq
  let A := W \ B
  let U (Q) := (Q \ Z) ∪ (E Q ∪ verts (Bq Q))
  have b : B ⊆ W := by
    intro e j; obtain ⟨Q,i,l⟩ := mem_biUnion.mp j; exact r.sub Q i l
  have eu : I ⊆ J := subset_union_right.trans s.sub
  have vw : verts W = J \ ((J ∩ Z) ∪ I) := m.2
  have bu : verts B ⊆ verts W := vmono b
  have jw := vw.subset.trans sdiff_subset
  have nw : Disjoint I (verts W) := by rw [vw]; exact disjoint_sdiff.mono_left subset_union_right
  have bj (Q) (i : Q ∈ C) : verts (Bq Q) ⊆ verts W := vmono (r.sub Q i)
  have ei (Q) (i : Q ∈ C) : E Q ⊆ I := fun _ j => mem_biUnion.mpr ⟨_,i,j⟩
  have dis (Q) (i : Q ∈ C) (T) (j : T ∈ C) (n : Q ≠ T) : Disjoint (U Q) (U T) := by
    have qy := (memBlocks.mp i).1.1
    have ty := (memBlocks.mp j).1.1
    have qt : Disjoint Q T := disjoint_left.mpr fun _ a b =>
      n (blockEqual (memBlocks.mp i) (memBlocks.mp j) a b)
    have sj (Q) (i : Q ∈ C) := union_subset ((ei Q i).trans eu) ((bj Q i).trans jw)
    apply disjoint_union_left.mpr
    refine ⟨disjoint_union_right.mpr ⟨(qt.mono_left sdiff_subset).mono_right sdiff_subset,
      (d.symm.mono_left (sdiff_subset.trans qy)).mono_right (sj _ j)⟩,disjoint_union_right.mpr
      ⟨(d.mono_left (sj _ i)).mono_right (sdiff_subset.trans ty),?_⟩⟩
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨s.dis Q i T j n,
      (nw.mono_left (ei _ i)).mono_right (bj _ j)⟩,disjoint_union_right.mpr
      ⟨(nw.symm.mono_left (bj _ i)).mono_right (ei _ j),
        m.1.separate (r.sub Q i) (r.sub T j) (r.separate Q i T j n)⟩⟩
  have one (Q) (i : Q ∈ C) : HasPM (forb G) (U Q) := by
    obtain ⟨L,l⟩ := (r.pattern Q i).2
    exact ⟨L,l.1.mono (filter_subset _ _),l.2⟩
  choose! L pm using one
  have q := mergeOn C U L pm dis
  have eq : C.biUnion U = (Y \ Z) ∪ (I ∪ verts B) := by
    ext x
    have a : x ∈ Y ↔ ∃ Q ∈ C, x ∈ Q := by
      rw [← memV,show verts C = Y from blockUnion _ _]
    simp only [U,I,B,mem_union,mem_biUnion,mem_sdiff,memV]
    clear * - a
    grind
  rw [eq] at q
  have va : verts A = verts W \ verts B := complementVerts m.1 b
  have dj : Disjoint (verts A) (verts (C.biUnion L)) := by
    rw [va,q.2]
    exact disjoint_union_right.mpr ⟨(d.mono_left (sdiff_subset.trans jw)).mono_right sdiff_subset,
      disjoint_union_right.mpr ⟨nw.symm.mono_left sdiff_subset,sdiff_disjoint⟩⟩
  have mg : Match G A := ⟨r.actual,(m.1.part sdiff_subset).two,(m.1.part sdiff_subset).uniq⟩
  refine ⟨_,⟨mg.merge (q.1.mono (filter_subset _ _)) dj,?_⟩,?_⟩
  · have n : Disjoint (J ∩ Z) I := specialDisjoint d z two s
    rw [joinVerts,va,q.2]
    ext x
    have t := disjoint_left.mp n
    have l : x ∈ verts W ↔ x ∈ J \ ((J ∩ Z) ∪ I) := by rw [vw]
    simp only [mem_union,mem_sdiff,mem_inter] at l ⊢
    grind
  intro e i h
  rcases mem_union.mp i with k|k
  · exact (mem_sdiff.mp k).1
  exact ((mem_filter.mp (q.1.sub k)).2 h).elim

def pocketTable (G : Edges V) (J Y Z : Finset V) :=
  (∀ Q ∈ blocks G Y, (portSet G J Q).card ≤ 5) ∧
  ∃ E, Special G J Y Z E ∧ SeparateClasses G J Y Z E ∧
    ∃ L, Table (hub G J Y) (eligible G J Y Z E) J (exposed G J Y Z E)
      (reward (prize G J Y Z E)) L J ∅ (must G J Y Z E).card

theorem pocketForward (g : Simple G) (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X))
    (h : Exterior G X J Y) (z : Z ⊆ J ∪ Y) (two : Z.card = 2) (m : RealInside G J Y Z M) :
    pocketTable G J Y Z := by
  obtain ⟨E,W,B,s,p,ok,r⟩ := projectPatterns v c h z two m
  obtain ⟨sizes,cl,sel,t⟩ := allocationReward v c h s p ok r
  refine ⟨fun _ i => (sizes _ i).1,E,s,cl,?_⟩
  obtain ⟨x,y,n,e⟩ := card_eq_two.mp s.two
  have a := s.sub
  rw [e] at a sel ⊢
  exact (boundedTerminal (filledSimple g J _) (insideVerts _ _) (filledElementary v c h)
    (a (by simp)) (a (by simp)) n (eligibleSub _ _ _ _ _) _ _).mpr ⟨_,sel,ok,t⟩

theorem pocketBackward (g : Simple G) (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X))
    (h : Exterior G X J Y) (z : Z ⊆ J ∪ Y) (two : Z.card = 2) (t : pocketTable G J Y Z) :
    ∃ M, PM G ((J ∪ Y) \ Z) M ∧
      ∀ F, MaxM G F → ∀ e ∈ M, ∀ f ∈ M, e ∈ F → f ∈ F → e = f := by
  obtain ⟨_,E,s,_,l⟩ := t
  obtain ⟨_,W,_,m,ok,target⟩ := (terminalIff (filledSimple g J (blocks G Y)) _ _ _ _ _).mp l
  obtain ⟨B,r,_⟩ := rewardAllocation v c h s m target
  have mw : PM (hub G J Y) (J \ exposed G J Y Z E) W :=
    ⟨m.1.mono (eligibleSub _ _ _ _ _),m.2⟩
  obtain ⟨M,p,q⟩ := liftAllocation (disjoint_sdiff.mono_right h.sub) z two s mw r
  refine ⟨_,p,?_⟩
  intro F f e i a j k u
  have ew := q e i ⟨_,f,k⟩
  have aw := q a j ⟨_,f,u⟩
  have sub (e) (l : e ∈ W) : e ⊆ J := fun _ b =>
    (mem_sdiff.mp (mw.2.subset (memV.mpr ⟨_,l,b⟩))).1
  exact ok _ ew _ aw ⟨_,(filledPM v c h).mpr (ordinaryPM v c f),
    mem_filter.mpr ⟨k,sub e ew⟩,mem_filter.mpr ⟨u,sub a aw⟩⟩

end General
