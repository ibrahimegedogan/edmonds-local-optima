module
public import Exterior
public import Completion

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {J Q Y D N : Finset V}

theorem peelPM (m : PM G X M) (i : x ∈ X) :
    ∃ y ∈ X, adj G x y ∧ PM G (X \ {x,y}) (M \ {{x,y}}) := by
  obtain ⟨y,h,k⟩ := matePair m.1 (m.2.symm.subset i)
  exact ⟨_,m.2.subset (memV.mpr ⟨_,k,by simp⟩),h,m.1.part sdiff_subset,
    by rw [complementVerts m.1 (singleton_subset_iff.mpr k),m.2]; simp [verts]⟩

theorem pmEven (h : HasPM G X) : X.card % 2 = 0 := by
  obtain ⟨F,p⟩ := h; rw [← p.2,p.1.count]; omega

theorem pmClosed (p : PM G X M) (c : Closed G X U) : HasPM G U := by
  obtain ⟨F,f,t⟩ := restrictClosed (pmMax p).toMatch c
  rw [p.2,inter_eq_right.mpr c.1] at t
  exact ⟨_,f,t⟩

theorem pocketReach (pm : HasPM G Y) (reach : Accessible G J Y) (i : Q ∈ blocks G Y) :
    HasPM G Q ∧ Accessible G J Q := by
  obtain ⟨M,m⟩ := pm
  have s := (memBlocks.mp i).1
  have p := pmClosed m s
  refine ⟨p,?_⟩
  intro y j
  obtain ⟨z,k,a,h,t,n,F,f⟩ := reach y (s.1 j)
  obtain ⟨L,l,u⟩ := restrictClosed (insideIff.mpr ⟨f.1,f.2.subset.trans sdiff_subset⟩) s
  rw [f.2,show (Y \ {y,z}) ∩ Q = Q \ {y,z} by ext; simp; have := s.1; grind] at u
  have zv : z ∈ Q := by
    by_contra b
    rw [show Q \ {y,z} = Q.erase y by ext; simp; grind] at u
    have r := l.count
    rw [u,card_erase_of_mem j] at r
    have := pmEven p
    have := card_pos.mpr (show Q.Nonempty from ⟨_,j⟩)
    omega
  exact ⟨_,zv,_,h,t,n,_,l,u⟩

theorem innerAdj (v : x ∈ X) (u : y ∈ X) (p : adj G x y) : adj (inside G X) x y :=
  adjInside.mpr ⟨p,v,u⟩

theorem splitRootPM (p : HasPM G Q) (c : Connected G Q) (a0 : a ∉ Q) (b0 : b ∉ Q)
    (n : a ≠ b) (sub : inside G Q ⊆ F)
    (l : Contact F a Q) (r : Contact F b Q)
    (h : ∀ x ∈ Q, ∃ y ∈ Q, (adj F a y ∨ adj F b y) ∧ x ≠ y ∧ HasPM G (Q \ {x,y})) :
    HasPM F (insert a (insert b Q)) := by
  let X := insert a (insert b Q)
  have u : Q ⊆ X := (subset_insert _ _).trans (subset_insert _ _)
  have ai : a ∈ X := mem_insert_self _ _
  have bi : b ∈ X := mem_insert_of_mem (mem_insert_self _ _)
  have cnt : X.card = Q.card + 2 := by simp [X,card_insert_of_notMem,b0,a0,n]
  by_contra k
  have mx (M) (t : Match (inside F X) M) (e : (verts M).card = Q.card) :
      MaxM (inside F X) M := by
    obtain ⟨N,m⟩ := maximum (inside F X)
    obtain ⟨w,j⟩ := insideIff.mp m.toMatch
    have bnd := card_le_card j
    have lt : (verts N).card < X.card := lt_of_le_of_ne bnd fun eq =>
      k ⟨_,w,eq_of_subset_of_card_le j eq.ge⟩
    rw [m.count,m.size] at lt
    rw [t.count] at e
    exact ⟨t,le_antisymm t.le (by omega)⟩
  obtain ⟨M,m⟩ := p
  have pm : Match F M := (pmMax m).toMatch.mono sub
  have mt := mx M (insideIff.mpr ⟨pm,m.2.subset.trans u⟩) (by rw [m.2])
  have root (x) (v : x ∈ X) (o : x ∉ Q) : x ∈ Dset F X :=
    mem_filter.mpr ⟨v,_,mt,by rw [m.2]; exact o⟩
  have dv : Q ⊆ Dset F X := by
    intro x i
    obtain ⟨y,j,w,d,A,t⟩ := h x i
    have f := (insideIff.mpr ⟨t.1,t.2.subset.trans sdiff_subset⟩).mono sub
    have one (z) (o : z ∉ Q) (zv : z ∈ X) (g : adj F z y) : x ∈ Dset F X := by
      obtain ⟨L,_,e⟩ := plusEdge f g (by simp [t.2,o]) (by simp [t.2])
      rw [t.2,show insert y (Q \ {x,y}) = Q.erase x by ext; simp; grind] at e
      have w := mx _ (insideIff.mpr ⟨L,by rw [e]; exact insert_subset zv ((erase_subset _ _).trans u)⟩)
        (by rw [e,card_insert_of_notMem (by simp [o]),card_erase_of_mem i]
            have := card_pos.mpr (show Q.Nonempty from ⟨_,i⟩); omega)
      exact mem_filter.mpr ⟨u i,_,w,by rw [e]; simp; grind⟩
    exact w.elim (one a a0 ai) (one b b0 bi)
  obtain ⟨U,t,z⟩ := blockExists F (root a ai a0)
  have qu : Q ⊆ U := by
    obtain ⟨x,j,e⟩ := l
    have s : Closed G Q (Q ∩ U) := by
      refine ⟨inter_subset_left,?_⟩
      intro x i y l g
      exact mem_inter.mpr ⟨l,(memBlocks.mp t).1.2 _ (mem_inter.mp i).2 _ (dv l)
        ⟨g.1,sub (innerAdj (mem_inter.mp i).1 l g).2⟩⟩
    have eq := c.2 _ s ⟨x,mem_inter.mpr ⟨j,(memBlocks.mp t).1.2 _ z _ (dv j) e⟩⟩
    exact eq.symm.subset.trans inter_subset_right
  obtain ⟨y,j,g⟩ := r
  have bu := (memBlocks.mp t).1.2 _ (qu j) _ (root b bi b0) (adjSym g)
  exact b0 (m.2.subset (blockSingle (memBlocks.mp t).2 (memBlocks.mp t).1.1 mt z
    (by rw [m.2]; exact a0) (mem_erase.mpr ⟨n.symm,bu⟩)))

def pocketSide (G : Edges V) (Q J : Finset V) :=
  Q.filter fun z => ∃ a ∈ J, adj G a z

theorem neighborCut {L R : Finset V} (p : HasPM G Q) (c : Connected G Q) (h : Accessible G J Q)
    (d : Disjoint J Q) (aJ : a ∈ J) (bJ : b ∈ J) (n : a ≠ b)
    (ls : L ⊆ Q) (rs : R ⊆ Q) (cover : pocketSide G Q J ⊆ L ∪ R)
    (l : L.Nonempty) (r : R.Nonempty) :
    ∃ x ∈ L, ∃ y ∈ R, x ≠ y ∧ HasPM G (Q \ {x,y}) := by
  let F := inside G Q ∪ contacts L {a} ∪ contacts R {b}
  have a0 := disjoint_left.mp d aJ
  have b0 := disjoint_left.mp d bJ
  have sub : inside G Q ⊆ F := subset_union_left.trans subset_union_left
  have aL (x) (i : x ∈ L) : adj F a x :=
    ⟨fun e => a0 (e.symm ▸ ls i),mem_union_left _ (mem_union_right _
      (contactMem.mpr ⟨_,mem_singleton_self _,_,i,rfl⟩))⟩
  have bR (x) (i : x ∈ R) : adj F b x :=
    ⟨fun e => b0 (e.symm ▸ rs i),mem_union_right _
      (contactMem.mpr ⟨_,mem_singleton_self _,_,i,rfl⟩)⟩
  have all (x) (i : x ∈ Q) : ∃ y ∈ Q, (adj F a y ∨ adj F b y) ∧ x ≠ y ∧ HasPM G (Q \ {x,y}) := by
    obtain ⟨y,j,z,k,f,u⟩ := h x i
    refine ⟨_,j,?_,u⟩
    exact (mem_union.mp (cover (mem_filter.mpr ⟨j,_,k,f⟩))).imp (aL _) (bR _)
  obtain ⟨_,i⟩ := l
  obtain ⟨_,j⟩ := r
  obtain ⟨M,m⟩ := splitRootPM p c a0 b0 n sub
    ⟨_,ls i,aL _ i⟩ ⟨_,rs j,bR _ j⟩ all
  have parts (e) (i : e ∈ F) : e ⊆ Q ∧ e ∈ G ∨
      (∃ x ∈ L, e = {a,x}) ∨ (∃ x ∈ R, e = {b,x}) := by
    rcases mem_union.mp i with u|u
    · rcases mem_union.mp u with v|v
      · exact .inl (mem_filter.mp v).symm
      obtain ⟨z,q,x,k,e⟩ := contactMem.mp v
      exact .inr (.inl ⟨_,k,by rw [e,mem_singleton.mp q]⟩)
    obtain ⟨z,q,x,k,e⟩ := contactMem.mp u
    exact .inr (.inr ⟨_,k,by rw [e,mem_singleton.mp q]⟩)
  obtain ⟨x,_,g,k⟩ := peelPM m (mem_insert_self _ _)
  have xl : x ∈ L := by
    rcases parts _ g.2 with l|⟨z,h,q⟩|⟨z,h,q⟩
    · exact (a0 (l.1 (mem_insert_self _ _))).elim
    · have : x ∈ ({a,z} : Finset V) := by rw [← q]; simp
      exact (mem_singleton.mp ((mem_insert.mp this).resolve_left g.1.symm)).symm ▸ h
    have : a ∈ ({b,z} : Finset V) := by rw [← q]; simp
    exact (a0 ((mem_singleton.mp ((mem_insert.mp this).resolve_left n)).symm ▸ rs h)).elim
  have xq := ls xl
  obtain ⟨y,yv,g',N'⟩ := peelPM k (x := b) (by simp [n.symm]; grind)
  have yr : y ∈ R := by
    rcases parts _ g'.2 with l|⟨z,h,q⟩|⟨z,h,q⟩
    · exact (b0 (l.1 (mem_insert_self _ _))).elim
    · have : b ∈ ({a,z} : Finset V) := by rw [← q]; simp
      exact (b0 ((mem_singleton.mp ((mem_insert.mp this).resolve_left n.symm)).symm ▸ ls h)).elim
    have : y ∈ ({b,z} : Finset V) := by rw [← q]; simp
    exact (mem_singleton.mp ((mem_insert.mp this).resolve_left g'.1.symm)).symm ▸ h
  have yq := rs yr
  have eq : (insert a (insert b Q) \ {a,x}) \ {b,y} = Q \ {x,y} := by ext; simp; grind
  rw [eq] at N'
  refine ⟨_,xl,_,yr,by simp at yv; grind,_,⟨?_,N'.1.two,N'.1.uniq⟩,N'.2⟩
  intro e u
  have z : e ⊆ Q := fun _ j => (mem_sdiff.mp (N'.2.subset (memV.mpr ⟨_,u,j⟩))).1
  rcases parts _ (N'.1.sub u) with p|⟨_,_,rfl⟩|⟨_,_,rfl⟩
  · exact p.2
  · exact (a0 (z (mem_insert_self _ _))).elim
  exact (b0 (z (mem_insert_self _ _))).elim



theorem neighborBridge (p : HasPM G Q) (c : Connected G Q) (h : Accessible G J Q)
    (d : Disjoint J Q) (aJ : a ∈ J) (bJ : b ∈ J) (n : a ≠ b)
    (s : S ⊆ J) (t : T ⊆ J) (cover : J ⊆ S ∪ T)
    (l : (pocketSide G Q S).Nonempty) (r : (pocketSide G Q T).Nonempty) :
    ∃ x ∈ pocketSide G Q S, ∃ y ∈ pocketSide G Q T, x ≠ y ∧ HasPM G (Q \ {x,y}) := by
  have eq : J = S ∪ T := Subset.antisymm cover (union_subset s t)
  apply neighborCut p c h d aJ bJ n (filter_subset _ _) (filter_subset _ _) _ l r
  intro x i
  obtain ⟨k,z,j,g⟩ := mem_filter.mp i
  rw [eq] at j
  exact mem_union.mpr ((mem_union.mp j).imp (fun v => mem_filter.mpr ⟨k,z,v,g⟩)
    (fun v => mem_filter.mpr ⟨k,z,v,g⟩))

def compatiblePairs (G : Edges V) (Q : Finset V) :=
  (Q.powersetCard 2).filter fun e => HasPM G (Q \ e)

theorem pocketNeighbors (p : HasPM G Q) (c : Connected G Q) (h : Accessible G J Q)
    (d : Disjoint J Q) (size : 2 ≤ J.card) :
    Connected (compatiblePairs G Q) (pocketSide G Q J) ∧
    ∀ x ∈ pocketSide G Q J, ∃ y ∈ pocketSide G Q J, adj (compatiblePairs G Q) x y := by
  have edge (x) (i : x ∈ Q) (y) (j : y ∈ Q) (n : x ≠ y) (l : HasPM G (Q \ {x,y})) :
      adj (compatiblePairs G Q) x y :=
    ⟨n,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨by simp [insert_subset_iff,i,j],card_pair n⟩,l⟩⟩
  have partner (x) (i : x ∈ Q) : ∃ y ∈ pocketSide G Q J, adj (compatiblePairs G Q) x y := by
    obtain ⟨y,j,z,k,g,n,t⟩ := h _ i
    exact ⟨_,mem_filter.mpr ⟨j,z,k,g⟩,edge x i y j n t⟩
  obtain ⟨x,i⟩ := c.1
  obtain ⟨y,j,_⟩ := partner x i
  refine ⟨⟨⟨y,j⟩,?_⟩,fun x k => partner x (mem_filter.mp k).1⟩
  intro S s ne
  apply Subset.antisymm s.1
  intro z zv
  by_contra n
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < J.card)
  obtain ⟨a,ha,k⟩ := exists_mem_ne size b
  let T := pocketSide G Q J \ S
  have sub : pocketSide G Q J ⊆ Q := filter_subset _ _
  have cover : pocketSide G Q J ⊆ S ∪ T := by unfold T; intro u l; simp [l]
  obtain ⟨u,w,v,t,r,q⟩ := neighborCut p c h d ha hb k (s.1.trans sub)
    (sdiff_subset.trans sub) cover ne ⟨z,mem_sdiff.mpr ⟨zv,n⟩⟩
  obtain ⟨l,o⟩ := mem_sdiff.mp t
  exact o (s.2 _ w _ l (edge _ (sub (s.1 w)) _ (sub l) r q))

def rootedPocket (G : Edges V) (J Q : Finset V) (a : V) :=
  inside G Q ∪ contacts (pocketSide G Q J) {a}

theorem pocketFC (p : HasPM G Q) (h : Accessible G J Q) (d : Disjoint J Q)
    (i : a ∈ J) : FC (rootedPocket G J Q a) (insert a Q) := by
  have n := disjoint_left.mp d i
  have sub : inside G Q ⊆ rootedPocket G J Q a := subset_union_left
  refine ⟨⟨a,mem_insert_self _ _⟩,?_⟩
  intro x l
  rcases mem_insert.mp l with rfl|j
  · obtain ⟨M,m⟩ := p
    rw [erase_insert n]
    exact ⟨_,(pmMax m).toMatch.mono sub,m.2⟩
  obtain ⟨y,k,z,r,t,u,M,m⟩ := h _ j
  have ag : adj (rootedPocket G J Q a) a y :=
    ⟨fun e => n (e.symm ▸ k),mem_union_right _ (contactMem.mpr
      ⟨_,mem_singleton_self _,_,mem_filter.mpr ⟨k,z,r,t⟩,rfl⟩)⟩
  have f := (insideIff.mpr ⟨m.1,m.2.subset.trans sdiff_subset⟩).mono sub
  have eq : (insert a Q).erase x \ {a,y} = Q \ {x,y} := by ext; simp; grind
  exact ⟨_,pmInsert ag (by simp; grind) (by simp [k,u.symm]) ⟨f,m.2.trans eq.symm⟩⟩

theorem exteriorPocket (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X))
    (h : Exterior G X J Y) (i : Q ∈ blocks G Y) (j : a ∈ J) :
    FC (rootedPocket G J Q a) (insert a Q) ∧
    Connected (compatiblePairs G Q) (pocketSide G Q J) ∧
    ∀ x ∈ pocketSide G Q J, ∃ y ∈ pocketSide G Q J, adj (compatiblePairs G Q) x y := by
  obtain ⟨p,r⟩ := pocketReach h.pm h.reach i
  have d : Disjoint J Q := disjoint_sdiff.mono_right ((memBlocks.mp i).1.1.trans h.sub)
  have even := pmEven (ordinaryElementary v c).1
  have pos := card_pos.mpr (show J.Nonempty from ⟨_,j⟩)
  exact ⟨pocketFC p r d j,pocketNeighbors p (memBlocks.mp i).2 r d (by omega)⟩

end General
