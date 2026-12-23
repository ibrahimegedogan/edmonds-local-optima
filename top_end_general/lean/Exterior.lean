module
public import OrdinaryRegion

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {J Y R D O : Finset V} {P : Edges V}

def Accessible (G : Edges V) (J Y : Finset V) :=
  ∀ y ∈ Y, ∃ z ∈ Y, ∃ a ∈ J, adj G a z ∧ y ≠ z ∧ HasPM G (Y \ {y,z})

structure Exterior (G : Edges V) (X J Y : Finset V) : Prop where
  sub : Y ⊆ X \ J
  pm : HasPM G Y
  reach : Accessible G J Y
  bound : ∀ M, Match G M → 2*(M \ inside M (J ∪ Y)).card + (J ∪ Y).card ≤ 2*nu G

theorem restrictInner (g : Simple G) (n : x ∉ S) (m : Match (contract G S x) M)
    (v : verts M ⊆ S) : Match G M := by
  have h := insideIff.mpr ⟨m,v⟩
  rw [contractInternal g n] at h
  exact (insideIff.mp h).1

theorem accessibleRoot (g : Simple G) (v : verts G ⊆ X) (n : x ∈ J)
    (s : Y ⊆ X \ J) (fc : FC (contract G (X \ J) x) (insert x Y)) :
    HasPM G Y ∧ Accessible G J Y := by
  let S := X \ J
  let P := contract G S x
  have k : x ∉ S := by simp [S,n]
  have o : x ∉ Y := fun t => k (s t)
  obtain ⟨M,m⟩ := fc.2 x (mem_insert_self _ _)
  rw [erase_insert o] at m
  refine ⟨⟨_,restrictInner g k m.1 (m.2.subset.trans s),m.2⟩,?_⟩
  intro y j
  have d : x ≠ y := fun t => o (t.symm ▸ j)
  obtain ⟨F,p⟩ := fc.2 y (mem_insert_of_mem j)
  obtain ⟨z,h,i⟩ := matePair p.1 (x := x) (by rw [p.2]; simp [d])
  obtain ⟨zy,zz⟩ := mem_erase.mp (p.2.subset (memV.mpr ⟨_,i,show z ∈ ({x,z} : Finset V) by simp⟩))
  have zv := (mem_insert.mp zz).resolve_left h.1.symm
  obtain ⟨a,b,l⟩ := (spokes g k (s zv)).mp h
  have av : a ∈ J := by_contra fun u => b (mem_sdiff.mpr ⟨v (memV.mpr ⟨_,l.2,by simp⟩),u⟩)
  have eq : verts (F \ {{x,z}}) = Y \ {y,z} := by
    rw [complementVerts p.1 (singleton_subset_iff.mpr i),p.2]
    ext; simp [verts]; grind
  exact ⟨_,zv,_,av,l,zy.symm,_,restrictInner g k (p.1.part sdiff_subset)
    (eq.subset.trans (sdiff_subset.trans s)),eq⟩

theorem tailEstimate (v : verts G ⊆ X) 
    (cl : Closed G (X \ R) U) (m : Match G M) :
    (M \ inside M U).card ≤ nu (inside G ((X \ U) \ R)) + R.card := by
  let H := G \ inside G U
  have p : Match (inside H X) (M \ inside M U) := by
    have q := m.part (show M \ inside M U ⊆ M from sdiff_subset)
    refine insideIff.mpr ⟨⟨?_,q.two,q.uniq⟩,(vmono q.sub).trans v⟩
    intro e i
    obtain ⟨j,k⟩ := mem_sdiff.mp i
    exact mem_sdiff.mpr ⟨m.sub j,fun t => k (mem_filter.mpr ⟨j,(mem_filter.mp t).2⟩)⟩
  apply p.le.trans
  apply (deletedLower H X R).trans
  apply Nat.add_le_add_right
  obtain ⟨F,f⟩ := maximum (inside H (X \ R))
  rw [← f.size]
  obtain ⟨h,b⟩ := insideIff.mp f.toMatch
  have a := h.mono (show H ⊆ G from sdiff_subset)
  apply Match.le
  refine insideIff.mpr ⟨a,fun x j => ?_⟩
  obtain ⟨xv,xr⟩ := mem_sdiff.mp (b j)
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xv,fun w => ?_⟩,xr⟩
  obtain ⟨e,i,l⟩ := memV.mp j
  apply (mem_sdiff.mp (h.sub i)).2
  refine mem_filter.mpr ⟨a.sub i,?_⟩
  intro y t
  by_cases n : x = y
  · exact n ▸ w
  have eq : ({x,y} : Finset V) = e := eq_of_subset_of_card_le
    (by simp [insert_subset_iff,l,t]) (by rw [card_pair n,h.two _ i])
  exact cl.2 x w y (b (memV.mpr ⟨_,i,t⟩)) ⟨n,eq.symm ▸ a.sub i⟩

theorem exteriorBarrier (g : Simple G) (sub : J ⊆ X) (i : x ∈ J)
    (y : Y ⊆ X \ J) (p : P = contract G (X \ J) x)
    (rx : R ⊆ X \ J) (cl : Closed P (insert x (X \ J) \ R) (insert x Y)) :
    Closed G (X \ R) (J ∪ Y) := by
  have n : x ∉ X \ J := by simp [i]
  have a : J ⊆ X \ R := by
    intro b h
    exact mem_sdiff.mpr ⟨sub h,fun r => (mem_sdiff.mp (rx r)).2 h⟩
  refine ⟨union_subset a (fun _ j => mem_sdiff.mpr ⟨(mem_sdiff.mp (y j)).1,
    (mem_sdiff.mp (cl.1 (mem_insert_of_mem j))).2⟩),?_⟩
  intro b h c j l
  by_cases t : c ∈ J
  · exact mem_union_left _ t
  have cs : c ∈ X \ J := mem_sdiff.mpr ⟨(mem_sdiff.mp j).1,t⟩
  have k : c ∈ insert x (X \ J) \ R := mem_sdiff.mpr ⟨mem_insert_of_mem cs,(mem_sdiff.mp j).2⟩
  have u : c ∈ insert x Y := by
    rcases mem_union.mp h with b'|b'
    · apply cl.2 _ (mem_insert_self _ _) _ k
      rw [p]; exact (spokes g n cs).mpr ⟨_,by simp [b'],l⟩
    apply cl.2 _ (mem_insert_of_mem b') _ k
    rw [p]
    have q := (adjInside.mpr ⟨l,y b',cs⟩)
    rw [← contractInternal g n] at q
    exact (adjInside.mp q).1
  exact mem_union_right _ ((mem_insert.mp u).resolve_left (fun e => t (e.symm ▸ i)))

def rootBlock (G : Edges V) (X J : Finset V) (x : V) (D : Finset V) :=
  let P := contract G (X \ J) x
  D ∈ blocks P (Dset P (insert x (X \ J))) ∧ x ∈ D

theorem chooseExterior (g : Simple G) (v : verts G ⊆ X)
    (c : J ∈ blocks (supported G) (Cset G X)) (i : x ∈ J) :
    ∃ D, rootBlock G X J x D ∧ Exterior G X J (D.erase x) := by
  let S := X \ J
  let W := insert x S
  let P := contract G S x
  let R := Bset P W
  have n : x ∉ S := by simp [S,i]
  have pv : verts P ⊆ W := contractAll _ _ _
  have nuP : nu P = nu (inside G S) := exteriorNu g v c i
  have xd : x ∈ Dset P W := by
    obtain ⟨M,m⟩ := maximum (inside P S)
    obtain ⟨t,b⟩ := insideIff.mp m.toMatch
    have eq : inside P S = inside G S := contractInternal g n
    refine mem_filter.mpr ⟨mem_insert_self _ _,M,?_,fun h => n (b h)⟩
    rw [allInside pv]
    exact ⟨t,by rw [m.size,eq,nuP]⟩
  obtain ⟨D,d,j⟩ := blockExists P xd
  let Y := D.erase x
  have ins : insert x Y = D := insert_erase j
  have ys : Y ⊆ S := by
    intro y l
    obtain ⟨u,h⟩ := mem_erase.mp l
    exact (mem_insert.mp (mem_filter.mp ((memBlocks.mp d).1.1 h)).1).resolve_left u
  have fc := gallaiFC (memBlocks.mp d)
  rw [← ins] at fc
  obtain ⟨pm,reach⟩ := accessibleRoot g v i ys fc
  refine ⟨D,⟨d,j⟩,ys,pm,reach,?_⟩
  change ∀ M, Match G M → 2*(M \ inside M (J ∪ Y)).card + (J ∪ Y).card ≤ 2*nu G
  have cl := closedTrans (closedD P W) (memBlocks.mp d).1
  rw [← ins] at cl
  have rx : R ⊆ S := by
    intro a l
    exact (mem_insert.mp (Bsub P W l)).resolve_left (fun h => (mem_sdiff.mp l).2 (h.symm ▸ xd))
  have jx := (ordinaryClosed v c).1
  have q := exteriorBarrier g jx i ys (show P = _ from rfl) rx cl
  intro M m
  have le := tailEstimate v q m
  obtain ⟨N,k⟩ := maximum (inside G ((X \ (J ∪ Y)) \ R))
  obtain ⟨a,u⟩ := insideIff.mp k.toMatch
  obtain ⟨F,f⟩ := pm
  have sub : verts N ⊆ S := by intro z h; have l := u h; simp [S] at l ⊢; tauto
  have d' : Disjoint (verts F) (verts N) := by rw [f.2]; exact disjoint_left.mpr fun _ j h => (mem_sdiff.mp (mem_sdiff.mp (u h)).1).2 (mem_union_right _ j)
  have h := f.1.merge a d'
  have hs : Match (inside P (W \ R)) (F ∪ N) := by
    have l : Match (inside G S) (F ∪ N) := insideIff.mpr ⟨h,by
      rw [joinVerts,f.2]; exact union_subset ys sub⟩
    rw [← contractInternal g n] at l
    refine insideIff.mpr ⟨(insideIff.mp l).1,?_⟩
    rw [joinVerts,f.2]
    exact union_subset ((subset_insert x Y).trans cl.1) (fun _ j => mem_sdiff.mpr
      ⟨mem_insert_of_mem (sub j),(mem_sdiff.mp (u j)).2⟩)
  have b := hs.le
  rw [card_union_of_disjoint (disjointEdges f.1 d'),k.size] at b
  have l := (stripRows P W).2
  rw [allInside pv,nuP] at l
  change nu (inside P (W \ R)) + R.card = _ at l
  obtain ⟨A,t⟩ := (ordinaryElementary v c).1
  have e := factorMax v c t
  have r := t.1.count
  have r' := f.1.count
  rw [t.2] at r
  rw [f.2] at r'
  rw [card_union_of_disjoint (disjoint_sdiff.mono_right ys)]
  unfold S at l
  omega

end General
