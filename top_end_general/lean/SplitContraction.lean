module
public import SharpSlice
public import ChainDP

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

def localGraph (G : Edges V) (X S : Finset V) := inside G S ∪ Hgraph G X
def foldGraph (G : Edges V) (X S : Finset V) (a : V) := contract (localGraph G X S) S a

theorem localSub (G : Edges V) (X S : Finset V) : localGraph G X S ⊆ G :=
  union_subset (filter_subset _ _) ((filter_subset _ _).trans (filter_subset _ _))

theorem localSimple (g : Simple G) (X S : Finset V) : Simple (localGraph G X S) :=
  fun e i => g e (localSub _ _ _ i)

theorem foldInside (g : Simple G) (X : Finset V) : inside G S ⊆ foldGraph G X S a := by
  intro e i
  obtain ⟨j,s⟩ := mem_filter.mp i
  obtain ⟨y,l⟩ := card_pos.mp (by rw [g _ j]; decide : 0 < e.card)
  exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_union_left _ i,
    not_disjoint_iff.mpr ⟨_,l,s l⟩⟩,ite_eq_left s⟩

theorem allowedPM (p : PM G X F) : F ⊆ Hgraph G X :=
  fun _ j => mem_filter.mpr ⟨(pmMax p).sub j,_,pmMax p,j⟩

theorem foldPM (g : Simple G) (s : S ⊆ X) (t : Tight G X S) (n : a ∉ S)
    (p : PM G X F) (i : e ∈ boundary F S) :
    PM (foldGraph G X S a) (insert a S) (insert (project S a e) (inside F S)) := by
  obtain ⟨j,c⟩ := mem_filter.mp i
  have ca : e ∈ boundary (localGraph G X S) S :=
    mem_filter.mpr ⟨mem_union_right _ (allowedPM p j),c⟩
  have k := localSimple g X S
  have w : project S a e ∈ foldGraph G X S a := mem_image_of_mem _ (touchingCross ca)
  have m : Match (foldGraph G X S a) (inside F S) := by
    have b := p.1.part (show inside F S ⊆ F from filter_subset _ _)
    exact ⟨(filter_subset_filter _ p.1.sub).trans (foldInside g X),b.two,b.uniq⟩
  have eq : (insert a S) \ project S a e = S \ e := by rw [crossingProject k ca]; ext; simp; grind
  obtain ⟨x,y,d,h⟩ := card_eq_two.mp (contractSimple k n _ w)
  have sub := projSub S a e
  rw [h] at w sub eq ⊢
  exact pmInsert ⟨d,w⟩ (sub (by simp)) (sub (by simp)) ⟨m,by rw [eq,interiorVerts t p s j c]⟩

theorem foldContains (g : Simple G) (_s : S ⊆ X) (t : Tight G X S) (_n : a ∉ S)
    (p : PM G X F) (i : e ∈ boundary F S) (j : f ∈ F) (h : ¬ Disjoint f S) :
    project S a f ∈ insert (project S a e) (inside F S) := by
  rcases incidentCross g (show f ∈ touching G S from mem_filter.mpr ⟨p.1.sub j,h⟩) with b|c
  · rw [show project S a f = f from ite_eq_left b]; exact mem_insert_of_mem (mem_filter.mpr ⟨j,b⟩)
  rw [card_le_one.mp (t F p).le f (mem_filter.mpr ⟨j,c⟩) e i]
  exact mem_insert_self _ _

theorem foldAllowed (g : Simple G) (s : S ⊆ X) (t : Tight G X S) (n : a ∉ S)
    (p : HasPM G X) (h : x ∈ S) (j : adj (Hgraph G X) x y) :
    adj (Hgraph (foldGraph G X S a) (insert a S)) x (if y ∈ S then y else a) := by
  obtain ⟨F,q,i⟩ := (mem_filter.mp j.2).2
  have m := maxPM q p
  obtain ⟨e,k⟩ := card_pos.mp (by rw [t F m]; decide : 0 < (boundary F S).card)
  have v := allowedPM (foldPM g s t n m k)
    (foldContains g s t n m k i (not_disjoint_iff.mpr ⟨_,mem_insert_self _ _,h⟩))
  split
  next l =>
    rw [project,ite_eq_left (show ({x,y} : Finset V) ⊆ S by simp [insert_subset_iff,h,l])] at v
    exact ⟨j.1,v⟩
  next l =>
    have eq : project S a {x,y} = {x,a} := by
      rw [project,ite_eq_right (by simp [insert_subset_iff,l])]
      ext; simp; grind
    rw [eq] at v
    exact ⟨fun e => n (e ▸ h),v⟩

theorem foldElementary (g : Simple G) (s : S ⊆ X) (t : Tight G X S) (n : a ∉ S)
    (p : Elementary G X) : Elementary (foldGraph G X S a) (insert a S) := by
  obtain ⟨F,m⟩ := p.1
  obtain ⟨e,k⟩ := card_pos.mp (by rw [t F m]; decide : 0 < (boundary F S).card)
  refine ⟨⟨_,foldPM g s t n m k⟩,⟨_,mem_insert_self _ _⟩,?_⟩
  have no (U) (h : Closed (Hgraph (foldGraph G X S a) (insert a S)) (insert a S) U)
      (ne : U.Nonempty) (o : a ∉ U) : False := by
    have sub : U ⊆ S := fun _ j => (mem_insert.mp (h.1 j)).resolve_left (fun l => o (l ▸ j))
    have cl : Closed (Hgraph G X) X U := by
      refine ⟨sub.trans s,?_⟩
      intro x i y _ v
      have l := foldAllowed g s t n p.1 (sub i) v
      have w := h.2 x i _ (by split; exact mem_insert_of_mem ‹_›; exact mem_insert_self _ _) l
      split at w
      · exact w
      exact (o w).elim
    have eq := p.2.2 U cl ne
    have b := (mem_filter.mp k).2
    exact crossesOutside (m.1.two _ (mem_filter.mp k).1) b
      (fun _ j => sub (eq.symm ▸ m.2.subset (memV.mpr ⟨_,(mem_filter.mp k).1,j⟩)))
  intro U h ne
  have v : a ∈ U := by_contra (no U h ne)
  exact Subset.antisymm h.1 fun y j => by_contra fun u =>
    no _ (closedRest h) ⟨_,mem_sdiff.mpr ⟨j,u⟩⟩ (by simp [v])

theorem foldScore (g : Simple G) (s : S ⊆ X) (t : Tight G X S) (n : a ∉ S)
    (p : HasPM G X) (ok : ScoreOne G X M) :
    ScoreOne (foldGraph G X S a) (insert a S) (inside M S) := by
  rintro e i f j ⟨F,m,l,r⟩
  obtain ⟨d,k,h⟩ := memV.mp (show a ∈ verts F by rw [m.2]; simp)
  have u := unproject (localSimple g X S) n m k h
  obtain ⟨b,v,rfl⟩ := mem_image.mp (m.1.sub k)
  have c := (incidentCross (localSimple g X S) v).resolve_left (fun q => by
    rw [project,ite_eq_left q] at h; exact n (q h))
  have w : b ∈ Hgraph G X := (mem_union.mp (mem_filter.mp v).1).resolve_left
    fun o => crossesOutside (g _ (mem_filter.mp o).1) c (mem_filter.mp o).2
  obtain ⟨P,q,bp⟩ := (mem_filter.mp w).2
  rw [projectDelete (localSimple g X S) (mem_filter.mpr ⟨(mem_filter.mp v).1,c⟩) n] at u
  have pm := replaceInterior t s (maxPM q p) bp c ⟨u.1.mono (localSub _ _ _),u.2⟩
  have keep (e) (i : e ∈ inside M S) (l : e ∈ F) : e ∈ F.erase (project S a b) :=
    mem_erase.mpr ⟨fun eq => n ((mem_filter.mp i).2 (eq.symm ▸ h)),l⟩
  exact ok _ (mem_filter.mp i).1 _ (mem_filter.mp j).1 ⟨_,pm,
    mem_union_right _ (keep e i l),mem_union_right _ (keep f j r)⟩

theorem liftTight (g : Simple G) (s : S ⊆ X) (t : Tight G X S) (n : a ∉ S)
    (r : U ⊆ S) (o : U.card % 2 = 1)
    (q : Tight (foldGraph G X S a) (insert a S) U) : Tight G X U := by
  apply (tightIff (r.trans s) o).mpr
  rintro e i f j ⟨F,m,l,k⟩
  obtain ⟨b,v⟩ := card_pos.mp (by rw [t F m]; decide : 0 < (boundary F S).card)
  have h := q _ (foldPM g s t n m v)
  have step (e) (w : e ∈ boundary G U) (z : e ∈ F) :
      project S a e ∈ boundary (insert (project S a b) (inside F S)) U ∧
      (a ∈ project S a e → e = b) ∧ (a ∉ project S a e → project S a e = e) := by
    have d := (mem_filter.mp (touchingCross w)).2
    have nd : ¬Disjoint e S := fun y => d (y.mono_right r)
    have eq : project S a e ∩ U = e ∩ U := by unfold project; split; rfl; ext; simp; grind
    refine ⟨mem_filter.mpr ⟨foldContains g s t n m v z nd,by
      unfold crosses; rw [eq]; exact (mem_filter.mp w).2⟩,?_,?_⟩
    · intro a'
      have cr := (incidentCross g (show e ∈ touching G S from mem_filter.mpr ⟨m.1.sub z,nd⟩)).resolve_left
        fun sub => n (sub (by rw [project,ite_eq_left sub] at a'; exact a'))
      exact card_le_one.mp (t F m).le e (mem_filter.mpr ⟨z,cr⟩) b v
    intro a'
    by_cases sub : e ⊆ S
    · exact ite_eq_left sub
    exact (a' (by rw [project,ite_eq_right sub]; simp)).elim
  obtain ⟨e',he,ke⟩ := step e i l
  obtain ⟨f',hf,kf⟩ := step f j k
  have eq := card_le_one.mp h.le _ e' _ f'
  by_cases u : a ∈ project S a e
  · exact (he u).trans (hf (eq ▸ u)).symm
  exact (ke u).symm.trans (eq.trans (kf (eq ▸ u)))

end General
