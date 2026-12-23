module
public import MarkerMap

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {Z R : Finset V} {P : Edges (Finset V)}

def pullShore (G : Edges V) (X : Finset V) (A : Edges V) :=
  X.filter fun x => markerAt G X x ∈ A

theorem projectedCross (k : e.card = 2) (l : e ⊆ X) :
    crosses (pullShore G X A) e ↔
      (e.image (markerAt G X)).card = 2 ∧ crosses A (e.image (markerAt G X)) := by
  have eq : e.image (markerAt G X) ∩ A = (e ∩ pullShore G X A).image (markerAt G X) := by
    ext R; simp only [pullShore,mem_image,mem_inter,mem_filter]; grind
  have hit : e ⊆ pullShore G X A ↔ e.image (markerAt G X) ⊆ A :=
    ⟨fun s => image_subset_iff.mpr fun _ i => (mem_filter.mp (s i)).2,
      fun s _ i => mem_filter.mpr ⟨l i,s (mem_image_of_mem _ i)⟩⟩
  have compat : crosses A (e.image (markerAt G X)) ↔ (e.image (markerAt G X) ∩ A).card = 1 := by
    unfold crosses
    apply iff_of_eq
    apply congrArg (fun S : Edges V => S.card = 1)
    ext; simp
  constructor
  · intro c
    have r : (e.image (markerAt G X) ∩ A).card = 1 := by
      obtain ⟨x,b⟩ := card_eq_one.mp c
      rw [eq,b,image_singleton,card_singleton]
    have t := card_lt_card (show e.image (markerAt G X) ∩ A ⊂ e.image (markerAt G X) from
      ⟨inter_subset_left,fun u => crossesOutside k c (hit.mpr (u.trans inter_subset_right))⟩)
    have q := card_image_le (f := markerAt G X) (s := e)
    exact ⟨by omega,compat.mpr r⟩
  rintro ⟨h,c⟩
  have b := card_pos.mpr (show (e ∩ pullShore G X A).Nonempty from by
    rw [compat,eq] at c
    obtain ⟨_,i⟩ := card_pos.mp (by rw [c]; decide : 0 < ((e ∩ pullShore G X A).image (markerAt G X)).card)
    obtain ⟨x,j,_⟩ := mem_image.mp i; exact ⟨_,j⟩)
  have t := card_lt_card (show e ∩ pullShore G X A ⊂ e from
    ⟨inter_subset_left,fun u => crossesOutside h c (hit.mp (u.trans inter_subset_right))⟩)
  unfold crosses; omega

theorem markerAllowed (g : Simple G) (v : verts G ⊆ X) (p : Elementary G X)
    (f : BlockForm G X Z) (j : e ∈ G) (h : (e.image (markerAt G X)).card = 2) :
    ∃ F, PM G X F ∧ e ∈ F := by
  obtain ⟨a,b,n,rfl⟩ := card_eq_two.mp (g _ j)
  have x := v (memV.mpr ⟨_,j,mem_insert_self _ _⟩)
  have y := v (memV.mpr ⟨_,j,show b ∈ ({a,b} : Finset V) by simp⟩)
  have out : b ∉ rows G X a := fun t => by simp [rowMarker p f x t] at h
  obtain ⟨F,m,k⟩ := (mem_filter.mp ((elementaryAllowed p x y ⟨n,j⟩).mpr out).2).2
  exact ⟨F,maxPM m p.1,k⟩

theorem markerPiece (g : Simple G) (v : verts G ⊆ X) (p : Elementary G X)
    (f : BlockForm G X Z) (i : A ∈ projected G X G) :
    ∃ F, PM G (pullShore G X A) F ∧ A ∈ projected G X F := by
  obtain ⟨k,r⟩ := mem_filter.mp i
  obtain ⟨e,j,rfl⟩ := mem_image.mp k
  obtain ⟨F,m,t⟩ := markerAllowed g v p f j r
  let A := e.image (markerAt G X)
  let U := pullShore G X A
  have h : A ∈ projected G X F := mem_filter.mpr ⟨mem_image_of_mem _ t,r⟩
  have pm := projectPerfect p f m
  have no : boundary F U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro d c
    obtain ⟨l,u⟩ := mem_filter.mp c
    obtain ⟨s,b⟩ := (projectedCross (m.1.two _ l) (show d ⊆ X from fun _ q =>
      m.2.subset (memV.mpr ⟨_,l,q⟩))).mp u
    have z : d.image (markerAt G X) ∈ projected G X F := mem_filter.mpr ⟨mem_image_of_mem _ l,s⟩
    obtain ⟨x,q,w⟩ := not_disjoint_iff.mp (mem_filter.mp (touchingCross c)).2
    exact crossesOutside s b (pm.1.uniq z h (mem_image_of_mem _ q) (mem_filter.mp w).2).subset
  have b := closedInside (show PM G (X \ ∅) F by simpa using m)
    (show U ⊆ X from filter_subset _ _) no
  rw [sdiff_empty] at b
  have sub : e ⊆ U := fun _ l => mem_filter.mpr
    ⟨m.2.subset (memV.mpr ⟨_,t,l⟩),mem_image_of_mem _ l⟩
  exact ⟨_,b,mem_filter.mpr ⟨mem_image_of_mem _ (show e ∈ inside F U from mem_filter.mpr ⟨t,sub⟩),r⟩⟩

theorem liftMarkers (g : Simple G) (v : verts G ⊆ X) (p : Elementary G X)
    (f : BlockForm G X Z) (m : PM (projected G X G) (markerVerts G X) P) :
    ∃ F, PM G X F ∧ projected G X F = P := by
  have one (A) (i : A ∈ P) := markerPiece g v p f (m.1.sub i)
  choose! L q k using one
  have dis (A) (i : A ∈ P) (B) (j : B ∈ P) (n : A ≠ B) :
      Disjoint (pullShore G X A) (pullShore G X B) :=
    disjoint_left.mpr fun _ l t => n (m.1.uniq i j (mem_filter.mp l).2 (mem_filter.mp t).2)
  have r := mergeOn P (pullShore G X) L q dis
  have eq : P.biUnion (pullShore G X) = X := by
    ext x
    constructor
    · intro j; obtain ⟨_,_,t⟩ := mem_biUnion.mp j; exact (mem_filter.mp t).1
    intro j
    obtain ⟨A,i,u⟩ := memV.mp (m.2.symm.subset (mem_image_of_mem _ j))
    exact mem_biUnion.mpr ⟨_,i,mem_filter.mpr ⟨j,u⟩⟩
  rw [eq] at r
  have h := projectPerfect p f r
  refine ⟨_,r,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro A i
    exact filter_subset_filter _ (image_mono _ (show L A ⊆ P.biUnion L from
      fun _ t => mem_biUnion.mpr ⟨_,i,t⟩)) (k A i)
  have a := h.1.count
  have b := m.1.count
  rw [h.2] at a
  rw [m.2] at b
  omega

theorem liftMarkerCut (p : Elementary G X) (f : BlockForm G X Z)
    (h : Tight (projected G X G) (markerVerts G X) A) :
    Tight G X (pullShore G X A) := by
  intro M m
  have r := h _ (projectPerfect p f m)
  let B := boundary M (pullShore G X A)
  have step (e) (i : e ∈ B) :
      e.image (markerAt G X) ∈ boundary (projected G X M) A := by
    obtain ⟨j,c⟩ := mem_filter.mp i
    obtain ⟨k,t⟩ := (projectedCross (m.1.two _ j)
      (show e ⊆ X from fun _ b => m.2.subset (memV.mpr ⟨_,j,b⟩))).mp c
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ j,k⟩,t⟩
  obtain ⟨F,i⟩ := card_pos.mp (by rw [r]; decide : 0 < (boundary (projected G X M) A).card)
  obtain ⟨j,c⟩ := mem_filter.mp i
  obtain ⟨k,t⟩ := mem_filter.mp j
  obtain ⟨e,l,rfl⟩ := mem_image.mp k
  have sub (d) (u : d ∈ M) : d ⊆ X := fun _ b => m.2.subset (memV.mpr ⟨_,u,b⟩)
  have eb : e ∈ B := mem_filter.mpr ⟨l,(projectedCross (m.1.two _ l) (sub e l)).mpr ⟨t,c⟩⟩
  obtain ⟨R,b⟩ := card_pos.mp (by rw [t]; decide : 0 < (e.image (markerAt G X)).card)
  have rv := image_mono (markerAt G X) (sub _ l) b
  have one := markerBoundary p f (show PM G (X \ ∅) M by simpa using m) (by simp) rv
  simp at one
  suffices B = {e} from by change B.card = 1; rw [this,card_singleton]
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨eb,fun d a => ?_⟩
  have eq := card_le_one.mp r.le _ (step _ a) _ i
  have u := (mem_filter.mp a).1
  exact card_le_one.mp one.le _ (mem_filter.mpr ⟨u,(markerCross (m.1.two _ u)
    (sub _ u)).mpr (by rw [eq]; exact ⟨t,b⟩)⟩) _ (mem_filter.mpr
      ⟨l,(markerCross (m.1.two _ l) (sub _ l)).mpr ⟨t,b⟩⟩)

end General
