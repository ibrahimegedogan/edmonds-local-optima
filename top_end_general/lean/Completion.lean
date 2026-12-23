module
public import PocketsGlobal

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z : V} {h k n : ℕ}


def contacts (X D : Finset V) : Edges V := (D ×ˢ X).image fun p => ({p.1,p.2} : Finset V)

def completed (G : Edges V) (X D : Finset V) := G ∪ contacts X D

theorem contactMem {D : Finset V} :
    e ∈ contacts X D ↔ ∃ d ∈ D, ∃ x ∈ X, e = {d,x} := by
  simp only [contacts,mem_image,mem_product]
  constructor
  · rintro ⟨⟨d,x⟩,⟨u,v⟩,rfl⟩
    exact ⟨d,u,x,v,rfl⟩
  rintro ⟨d,u,x,v,rfl⟩
  exact ⟨(d,x),⟨u,v⟩,rfl⟩

theorem pairOff {D : Finset V} (ds : Disjoint D X) (sub : S ⊆ X) (cnt : D.card = S.card) :
    ∃ A, PM (contacts X D) (D ∪ S) A ∧ A.card = D.card := by
  induction D using Finset.induction_on generalizing S with
  | empty =>
    have e : S = ∅ := card_eq_zero.mp (by simpa using cnt.symm)
    exact ⟨∅,⟨blank _,by simp [e,verts]⟩,rfl⟩
  | @insert d D out ih =>
    rw [card_insert_of_notMem out] at cnt
    obtain ⟨x,j⟩ := card_pos.mp (by omega : 0 < S.card)
    have dX := disjoint_insert_left.mp ds
    obtain ⟨A,⟨m,t⟩,n⟩ := ih dX.2 ((erase_subset x S).trans sub)
      (by rw [card_erase_of_mem j]; omega)
    have c : contacts X D ⊆ contacts X (insert d D) := by
      intro e l
      obtain ⟨b,i,y,k,r⟩ := contactMem.mp l
      exact contactMem.mpr ⟨b,mem_insert_of_mem i,y,k,r⟩
    have de : d ≠ x := fun eq => dX.1 (eq.symm ▸ sub j)
    have a : adj (contacts X (insert d D)) d x :=
      ⟨de,contactMem.mpr ⟨_,mem_insert_self _ _,_,sub j,rfl⟩⟩
    have xd := disjoint_right.mp dX.2 (sub j)
    obtain ⟨f,r,u⟩ := plusEdge (m.mono c) a (by rw [t]; simp [out]; grind) (by simp [t,xd])
    refine ⟨_,⟨f,?_⟩,?_⟩
    · rw [u,t]; ext; simp; grind
    rw [r,n,card_insert_of_notMem out]

variable {D : Finset V}

theorem countDummy (ds : Disjoint D X) (m : Match (contacts X D) A) :
    (verts A ∩ D).card = A.card := by
  have h := shoreCount m D
  have b : boundary A D = A := by
    ext e
    refine ⟨fun i => (mem_filter.mp i).1,fun i => mem_filter.mpr ⟨i,?_⟩⟩
    obtain ⟨d,u,x,v,rfl⟩ := contactMem.mp (m.sub i)
    have xn := disjoint_right.mp ds v
    exact (pairCross (x := d) (y := x) (fun eq => xn (eq ▸ u))).mpr (.inl ⟨u,xn⟩)
  have z : inside A D = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e i
    obtain ⟨j,t⟩ := mem_filter.mp i
    obtain ⟨d,u,x,v,rfl⟩ := contactMem.mp (m.sub j)
    exact disjoint_right.mp ds v (t (by simp))
  simpa [z,b] using h

theorem dummyRestrict (v : verts G ⊆ X) (ds : Disjoint D X)
    (m : Match (completed G X D) M) (all : D ⊆ verts M) :
    Match G (M ∩ G) ∧ M.card = (M ∩ G).card + D.card := by
  have r := m.part (inter_subset_left : M ∩ G ⊆ M)
  have t : Match G (M ∩ G) := ⟨inter_subset_right,r.two,r.uniq⟩
  have j := m.part (show M \ G ⊆ M from sdiff_subset)
  have k : Match (contacts X D) (M \ G) := by
    refine ⟨?_,j.two,j.uniq⟩
    intro e i
    exact (mem_union.mp (j.sub i)).resolve_left (mem_sdiff.mp i).2
  have sub : D ⊆ verts (M \ G) := by
    intro d l
    obtain ⟨e,i,p⟩ := memV.mp (all l)
    exact memV.mpr ⟨e,mem_sdiff.mpr ⟨i,fun u =>
      disjoint_left.mp ds l (v (memV.mpr ⟨_,u,p⟩))⟩,p⟩
  have h := countDummy ds k
  rw [inter_eq_right.mpr sub] at h
  have := card_sdiff_add_card_inter M G
  exact ⟨t,by omega⟩

theorem dummyExtend (v : verts G ⊆ X) (ds : Disjoint D X)
    (m : Match G M) (fit : 2*M.card+D.card ≤ X.card) :
    ∃ F, Match (completed G X D) F ∧ D ⊆ verts F ∧ F ∩ G = M ∧
      F.card = M.card + D.card ∧ verts F ⊆ X ∪ D := by
  have u := (vmono m.sub).trans v
  obtain ⟨S,p,t⟩ := exists_subset_card_eq (s := X \ verts M) (n := D.card)
    (by rw [card_sdiff_of_subset u,m.count]; omega)
  obtain ⟨A,⟨a,r⟩,k⟩ := pairOff ds (p.trans sdiff_subset) t.symm
  have q : Disjoint (verts M) (verts A) := by
    rw [r,disjoint_union_right]
    exact ⟨ds.symm.mono_left u,disjoint_sdiff.mono_right p⟩
  have f := (m.mono (show G ⊆ completed G X D from subset_union_left)).merge
    (a.mono subset_union_right) q
  refine ⟨_,f,?_,?_,?_,?_⟩
  · rw [joinVerts,r]
    exact subset_union_left.trans subset_union_right
  · ext e
    constructor
    · intro h
      obtain ⟨l,b⟩ := mem_inter.mp h
      rcases mem_union.mp l with i|i
      · exact i
      obtain ⟨d,s,x,_,rfl⟩ := contactMem.mp (a.sub i)
      exact (disjoint_left.mp ds s (v (memV.mpr ⟨_,b,by simp⟩))).elim
    exact fun i => mem_inter.mpr ⟨mem_union_left _ i,m.sub i⟩
  · rw [card_union_of_disjoint (disjointEdges m q),k]
  rw [joinVerts,r]
  exact union_subset (u.trans subset_union_left)
    (union_subset subset_union_right ((p.trans sdiff_subset).trans subset_union_left))


theorem completionPM (v : verts G ⊆ X) (ds : Disjoint D X)
    (cnt : D.card + 2*nu G = X.card) :
    MaxM G M ↔ ∃ F, PM (completed G X D) (X ∪ D) F ∧ F ∩ G = M := by
  have size := card_union_of_disjoint ds.symm
  constructor
  · intro m
    obtain ⟨F,f,_,eq,h,u⟩ := dummyExtend v ds m.toMatch (by rw [m.size]; omega)
    exact ⟨_,⟨f,eq_of_subset_of_card_le u (by rw [f.count,h,m.size]; omega)⟩,eq⟩
  rintro ⟨F,⟨f,q⟩,rfl⟩
  obtain ⟨m,r⟩ := dummyRestrict v ds f (by rw [q]; exact subset_union_right)
  have := f.count
  rw [q] at this
  exact ⟨m,by omega⟩

theorem completionScore (v : verts G ⊆ X) (ds : Disjoint D X)
    (cnt : D.card + 2*nu G = X.card) (m : Match G M) :
    best G (nu G) M ≤ 1 ↔ ScoreOne (completed G X D) (X ∪ D) M := by
  rw [pairScore]
  constructor
  · rintro h e i f j ⟨F,p,a,b⟩
    exact h _ ((completionPM v ds cnt).mpr ⟨F,p,rfl⟩)
      _ i _ j (mem_inter.mpr ⟨a,m.sub i⟩) (mem_inter.mpr ⟨b,m.sub j⟩)
  intro h L l e i f j a b
  obtain ⟨F,p,rfl⟩ := (completionPM v ds cnt).mp l
  exact h _ i _ j ⟨_,p,(mem_inter.mp a).1,(mem_inter.mp b).1⟩

def CompletedWitness (G : Edges V) (X D : Finset V) (F : Edges V) :=
  Match (completed G X D) F ∧ D ⊆ verts F ∧ verts F ⊆ X ∪ D ∧
  ((X ∪ D) \ verts F).card = 2 ∧ ScoreOne (completed G X D) (X ∪ D) (F ∩ G)

theorem dummyEquivalence (v : verts G ⊆ X) (ds : Disjoint D X)
    (cnt : D.card + 2*nu G = X.card) :
    good G M ↔ ∃ F, CompletedWitness G X D F ∧ F ∩ G = M := by
  have size := card_union_of_disjoint ds.symm
  constructor
  · rintro ⟨m,h,k⟩
    obtain ⟨F,f,d,r,b,u⟩ := dummyExtend v ds m (by omega)
    refine ⟨F,⟨f,d,u,?_,by rw [r]; exact (completionScore v ds cnt m).mp k⟩,r⟩
    rw [card_sdiff_of_subset u,f.count]
    omega
  rintro ⟨F,⟨f,d,u,h,k⟩,rfl⟩
  obtain ⟨m,r⟩ := dummyRestrict v ds f d
  rw [card_sdiff_of_subset u,f.count] at h
  exact ⟨m,by omega,(completionScore v ds cnt m).mpr k⟩

end General
