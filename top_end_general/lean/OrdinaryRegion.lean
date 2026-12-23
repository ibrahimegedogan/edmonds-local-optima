module
public import DeficientSearch

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {J Y : Finset V}

theorem insideVerts (M : Edges V) (J : Finset V) : verts (inside M J) ⊆ J := by
  intro x h; obtain ⟨_,i,j⟩ := memV.mp h; exact (mem_filter.mp i).2 j

theorem insidePart (m : Match G M) (J : Finset V) : Match G (inside M J) :=
  m.part (filter_subset _ _)

theorem closedMax (v : verts G ⊆ X) (c : Closed (supported G) X J)
    (m : MaxM G M) : boundary M J = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e i
  obtain ⟨j,l⟩ := mem_filter.mp i
  obtain ⟨_,x,y⟩ := not_disjoint_iff.mp (mem_filter.mp (touchingCross i)).2
  exact crossesOutside (m.two _ j) l
    (closedEdge ((vmono (filter_subset _ _)).trans v) c (supportedMax m) j x y)

theorem ordinaryClosed (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X)) :
    Closed (supported G) X J := closedTrans (closedRest (deficientClosed v)) (memBlocks.mp c).1

theorem ordinaryPM (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X))
    (m : MaxM G M) : PM G J (inside M J) := by
  have l := ordinaryClosed v c
  have sub : J ⊆ verts M := by
    intro x i
    have h := (mem_sdiff.mp ((memBlocks.mp c).1.1 i)).2
    exact by_contra fun n => h (mem_union_left _ (mem_filter.mpr ⟨l.1 i,_,by
      rw [allInside v]; exact m,n⟩))
  have h := closedInside (matchHoles v m.toMatch) l.1 (closedMax v l m)
  have eq : J \ (X \ verts M) = J := by ext; simp; grind
  rw [eq] at h
  exact h

theorem ordinaryElementary (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X)) :
    Elementary G J := by
  obtain ⟨M,m⟩ := maximum G
  refine ⟨⟨_,ordinaryPM v c m⟩,(memBlocks.mp c).2.1,?_⟩
  intro U h ne
  apply (memBlocks.mp c).2.2 U ⟨h.1,?_⟩ ne
  intro x i y j t
  obtain ⟨F,f,k⟩ := (mem_filter.mp t.2).2
  exact h.2 _ i _ j ⟨t.1,allowedPM (ordinaryPM v c f)
    (mem_filter.mpr ⟨k,by simp [insert_subset_iff,h.1 i,j]⟩)⟩

theorem factorMax (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X))
    (p : PM G J F) : F.card + nu (inside G (X \ J)) = nu G := by
  obtain ⟨N,n⟩ := maximum (inside G (X \ J))
  obtain ⟨t,k⟩ := insideIff.mp n.toMatch
  have d : Disjoint (verts F) (verts N) := by rw [p.2]; exact disjoint_sdiff.mono_right k
  have a := (p.1.merge t d).le
  rw [card_union_of_disjoint (disjointEdges p.1 d),n.size] at a
  obtain ⟨M,m⟩ := maximum G
  have b := ordinaryPM v c m
  have sub : inside M J ⊆ M := filter_subset _ _
  have r : Match (inside G (X \ J)) (M \ inside M J) := insideIff.mpr ⟨m.part sdiff_subset,by
    rw [complementVerts m.toMatch sub,b.2]
    exact sdiff_subset_sdiff ((vmono m.sub).trans v) (Subset.refl _)⟩
  have u := r.le
  rw [card_sdiff_of_subset sub,m.size,(pmMax b).size,← (pmMax p).size] at u
  omega

theorem contractInternal (g : Simple G) (n : x ∉ S) :
    inside (contract G S x) S = inside G S := by
  ext e
  constructor
  · intro i
    obtain ⟨k,s⟩ := mem_filter.mp i
    obtain ⟨e,t,rfl⟩ := mem_image.mp k
    rcases incidentCross g t with h|h
    · rw [show project S x e = e from ite_eq_left h]
      exact mem_filter.mpr ⟨(mem_filter.mp t).1,h⟩
    rw [crossingProject g (mem_filter.mpr ⟨(mem_filter.mp t).1,h⟩)] at s
    exact (n (s (mem_insert_self _ _))).elim
  intro i
  obtain ⟨j,h⟩ := mem_filter.mp i
  obtain ⟨a,u⟩ := card_pos.mp (by rw [g _ j]; decide : 0 < e.card)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_filter.mpr ⟨j,
    not_disjoint_iff.mpr ⟨_,u,h u⟩⟩,ite_eq_left h⟩,h⟩

theorem spokes (g : Simple G) (n : x ∉ S) (j : y ∈ S) :
    adj (contract G S x) x y ↔ ∃ a ∉ S, adj G a y := by
  constructor
  · intro t
    obtain ⟨e,k,h⟩ := mem_image.mp t.2
    rcases incidentCross g k with l|l
    · rw [show project S x e = e from ite_eq_left l] at h
      exact (n (l (h.symm ▸ mem_insert_self _ _))).elim
    have r : e ∈ boundary G S := mem_filter.mpr ⟨(mem_filter.mp k).1,l⟩
    rw [crossingProject g r] at h
    obtain ⟨u,o,a,b,d,rfl⟩ := crossPairIn g r
    have eq : y ∈ insert x (({u,a} : Finset V) ∩ S) := by rw [h]; simp
    have yu : y = u := by simp at eq; grind
    exact ⟨_,b,yu.symm ▸ adjSym d⟩
  rintro ⟨a,k,l⟩
  refine ⟨fun h => n (h.symm ▸ j),mem_image.mpr ⟨{a,y},mem_filter.mpr
    ⟨l.2,not_disjoint_iff.mpr ⟨y,by simp,j⟩⟩,?_⟩⟩
  rw [project,ite_eq_right (by simp [insert_subset_iff,k])]
  ext; simp; grind

theorem exteriorNu (g : Simple G) (v : verts G ⊆ X)
    (c : J ∈ blocks (supported G) (Cset G X)) (i : x ∈ J) :
    nu (contract G (X \ J) x) = nu (inside G (X \ J)) := by
  let S := X \ J
  let R := contract G S x
  have n : x ∉ S := by simp [S,i]
  have eq : inside R S = inside G S := contractInternal g n
  obtain ⟨N,t⟩ := maximum (inside R S)
  have low := (insideIff.mp t.toMatch).1.le
  rw [t.size,eq] at low
  apply le_antisymm _ low
  by_contra! bad
  obtain ⟨M,m⟩ := maximum R
  have sub := (vmono m.sub).trans (contractAll G S x)
  have hit : x ∈ verts M := by
    by_contra k
    have l := (insideIff.mpr ⟨m.toMatch,show verts M ⊆ S from fun _ j =>
      (mem_insert.mp (sub j)).resolve_left fun e => k (e ▸ j)⟩).le
    rw [eq,m.size] at l
    exact bad.not_ge l
  obtain ⟨y,h,j⟩ := matePair m.toMatch hit
  have yv := (mem_insert.mp (sub (memV.mpr ⟨_,j,show y ∈ ({x,y} : Finset V) by simp⟩))).resolve_left h.1.symm
  obtain ⟨a,out,d⟩ := (spokes g n yv).mp h
  have aj : a ∈ J := by_contra fun k => out (mem_sdiff.mpr ⟨v (memV.mpr ⟨_,d.2,by simp⟩),k⟩)
  obtain ⟨F,f⟩ := (ordinaryElementary v c).1
  obtain ⟨b,ag,l⟩ := matePair f.1 (x := a) (by rw [f.2]; exact aj)
  let A := F.erase {a,b}
  let B := M.erase {x,y}
  have u := f.1.part (erase_subset {a,b} F)
  have r := m.part (erase_subset {x,y} M)
  have bs : verts B ⊆ S := fun _ k => (mem_insert.mp (sub (vmono (erase_subset _ _) k))).resolve_left
    (fun e => eraseVertex m.toMatch j (mem_insert_self _ _) (show x ∈ verts B from e ▸ k))
  have mb : Match (inside R S) B := insideIff.mpr ⟨r,bs⟩
  rw [eq] at mb
  have as' : verts A ⊆ J := (vmono (erase_subset _ _)).trans f.2.subset
  have dis : Disjoint (verts A) (verts B) := (disjoint_sdiff.mono_left as').mono_right bs
  have m' := u.merge (insideIff.mp mb).1 dis
  have a0 : a ∉ verts (A ∪ B) := by
    rw [joinVerts]; exact fun k => (mem_union.mp k).elim (eraseVertex f.1 l (mem_insert_self _ _))
      (fun b => (mem_sdiff.mp (bs b)).2 aj)
  have y0 : y ∉ verts (A ∪ B) := by
    rw [joinVerts]; exact fun k => (mem_union.mp k).elim (fun b => (mem_sdiff.mp yv).2 (as' b))
      (eraseVertex m.toMatch j (by simp))
  obtain ⟨p,k,_⟩ := plusEdge m' d a0 y0
  have mx : MaxM G (insert {a,y} (A ∪ B)) := by
    refine ⟨p,le_antisymm p.le ?_⟩
    change (insert ({a,y} : Finset V) (A ∪ B)).card = _ at k
    rw [k,card_union_of_disjoint (disjointEdges u dis)]
    unfold B
    rw [card_erase_of_mem l,card_erase_of_mem j,m.size]
    have := factorMax v c f
    change nu (inside G (X \ J)) < nu R at bad
    have := card_pos.mpr (show F.Nonempty from ⟨_,l⟩)
    omega
  exact (mem_sdiff.mp yv).2 ((ordinaryClosed v c).2 a aj y (mem_sdiff.mp yv).1
    ⟨d.1,(supportedMax mx).sub (mem_insert_self _ _)⟩)

end General
