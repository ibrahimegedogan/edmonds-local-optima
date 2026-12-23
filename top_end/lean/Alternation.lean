module
public import Pairs

@[expose] public section
noncomputable section
open Classical Finset
namespace TopEnd
variable {V : Type} {G M F A B U : Edges V} {e f : Finset V} {x y : V} {n r c : ℕ}

/-- Edge-set form of an alternating simple path. The new matching A and
    old matching hit M A alternate, with no proper improving subpath. -/
structure Aug (G M A : Edges V) : Prop where
  valid : Match G A
  gain : (hit M A).card < A.card
  minimal : ∀ B ⊂ A, B.card ≤ (hit M B).card

theorem extract (h : Match G F) (p : (hit M F).card < F.card) :
    ∃ A ⊆ F, Aug G M A := by
  let s := F.powerset.filter fun B => (hit M B).card < B.card
  obtain ⟨A,q,u⟩ := exists_min_image s card
    ⟨F,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,p⟩⟩
  obtain ⟨l,t⟩ := mem_filter.mp q
  have sub := mem_powerset.mp l
  refine ⟨_,sub,h.part sub,t,fun B b => le_of_not_gt fun z => ?_⟩
  exact (card_lt_card b).not_ge (u B (mem_filter.mpr
    ⟨mem_powerset.mpr (b.1.trans sub),z⟩))

theorem Aug.balance (p : Aug G M A) : A.card = (hit M A).card + 1 := by
  obtain ⟨e,h⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt p.gain)
  have l := (p.minimal _ (erase_ssubset h)).trans
    (card_le_card (hitMono (M := M) (erase_subset e A)))
  rw [card_erase_of_mem h] at l
  have := p.gain
  omega

theorem Aug.both (p : Aug G M A) (m : Match G M) (h : e ∈ hit M A) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ ∃ x ∈ a, ∃ y ∈ b, e = {x,y} := by
  obtain ⟨s,x,l,r⟩ := mem_filter.mp h
  obtain ⟨a,q,z⟩ := memV.mp r
  have eq : hit M (A.erase a) = hit M A := by
    apply eq_of_subset_of_card_le (hitMono (erase_subset _ _))
    have w := p.minimal _ (erase_ssubset q)
    rw [card_erase_of_mem q,p.balance] at w
    simpa using w
  obtain ⟨_,y,i,j⟩ := mem_filter.mp (show e ∈ hit M (A.erase a) from eq.symm ▸ h)
  obtain ⟨b,t,u⟩ := memV.mp j
  obtain ⟨ne,v⟩ := mem_erase.mp t
  have xy : x ≠ y := fun e => ne (p.valid.uniq v q u (e ▸ z))
  refine ⟨a,q,b,v,ne.symm,x,z,y,u,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · simpa [insert_subset_iff] using And.intro l i
  rw [m.two _ s,card_pair xy]

theorem Aug.closed (p : Aug G M A) (m : Match G M) : verts (hit M A) ⊆ verts A := by
  intro x h
  obtain ⟨e,q,z⟩ := memV.mp h
  obtain ⟨a,l,b,r,_,u,i,v,j,rfl⟩ := p.both m q
  simp at z
  rcases z with rfl|rfl
  · exact memV.mpr ⟨a,l,i⟩
  exact memV.mpr ⟨b,r,j⟩

theorem Aug.newEdges (p : Aug G M A) (m : Match G M) : Disjoint A M := by
  apply disjoint_left.mpr
  intro e h k
  obtain ⟨a,l,b,r,n,x,i,y,j,rfl⟩ := p.both m (hitSelf m k h)
  exact n ((p.valid.uniq l h i (by simp)).trans (p.valid.uniq h r (by simp) j))

theorem Aug.ends (p : Aug G M A) (m : Match G M) : (verts A \ verts M).card = 2 := by
  have eq : verts A ∩ verts M = verts (hit M A) := by
    refine Subset.antisymm ?_ (subset_inter (p.closed m) (vmono (hitSub _ _)))
    intro x h
    obtain ⟨l,r⟩ := mem_inter.mp h
    obtain ⟨e,z,y⟩ := memV.mp r
    exact memV.mpr ⟨e,mem_filter.mpr ⟨z,x,y,l⟩,y⟩
  have t := card_sdiff_add_card_inter (verts A) (verts M)
  rw [eq,(m.part (hitSub M A)).count,p.valid.count,p.balance] at t
  omega

/-- Every nontrivial partition of the new edges is crossed by an old edge. -/
theorem Aug.connected (p : Aug G M A) (u : B ⊂ A) (v : B.Nonempty) :
    ∃ e ∈ hit M B, e ∈ hit M (A \ B) := by
  by_contra! bad
  have d : Disjoint (hit M B) (hit M (A \ B)) := disjoint_left.mpr bad
  have sub : hit M B ∪ hit M (A \ B) ⊆ hit M A :=
    union_subset (hitMono u.1) (hitMono sdiff_subset)
  have l := card_le_card sub
  rw [card_union_of_disjoint d] at l
  obtain ⟨x,h⟩ := v
  have t := p.minimal (A \ B) ((ssubset_iff_of_subset sdiff_subset).mpr
    ⟨x,u.1 h,fun z => (mem_sdiff.mp z).2 h⟩)
  rw [card_sdiff_of_subset u.1] at t
  have := p.minimal _ u
  have := p.gain
  omega

theorem Aug.flip (p : Aug G M A) (m : Match G M) :
    ∃ F, Match G F ∧ F.card = M.card+1 ∧ (F \ M).card = A.card := by
  let U := M \ hit M A
  have l : U ⊆ M := sdiff_subset
  have d : Disjoint (verts U) (verts A) := by
    apply disjoint_left.mpr
    intro x i j
    obtain ⟨e,z,h⟩ := memV.mp i
    exact (mem_sdiff.mp z).2 (mem_filter.mpr ⟨l z,x,h,j⟩)
  refine ⟨U ∪ A,(m.part l).merge p.valid d,?_,?_⟩
  · rw [card_union_of_disjoint ((p.newEdges m).symm.mono_left l)]
    have b : U.card = M.card - (hit M A).card := card_sdiff_of_subset (hitSub _ _)
    have := card_le_card (hitSub M A)
    have := p.balance
    omega
  have eq : (U ∪ A) \ M = A := by
    ext x
    simp only [mem_sdiff,mem_union]
    have : x ∈ A → x ∉ M := fun h => disjoint_left.mp (p.newEdges m) h
    have : x ∈ U → x ∈ M := fun h => l h
    grind
  rw [eq]

theorem more (h : Match G F) (_m : Match G M) (gt : M.card < F.card) :
    ∃ A ⊆ F, Aug G M A :=
  extract h ((card_le_card (hitSub M F)).trans_lt gt)

theorem chargeAux {M F : Edges V} (m : Match G M) (u : Match G F)
    (lo : ∀ A ⊆ F, Aug G M A → r ≤ A.card) :
    (F.card-M.card)*r ≤ (F \ M).card := by
  by_cases b : F.card ≤ M.card
  · simp [Nat.sub_eq_zero_of_le b]
  obtain ⟨A,s,p⟩ := more u m (by omega)
  let C := M \ hit M A
  let D := F \ A
  have t : D ⊆ F := sdiff_subset
  have l : C ⊆ M := sdiff_subset
  have dis := u.separate s t (disjoint_sdiff_self_right)
  have same (B : Edges V) (v : B ⊆ D) : hit C B = hit M B := by
    refine Subset.antisymm (fun e z => ?_) (fun e z => ?_)
    · exact mem_filter.mpr ⟨l (mem_filter.mp z).1,(mem_filter.mp z).2⟩
    obtain ⟨q,x,i,j⟩ := mem_filter.mp z
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨q,fun w =>
      disjoint_left.mp dis (p.closed m (memV.mpr ⟨e,w,i⟩)) (vmono v j)⟩,x,i,j⟩
  have next (B : Edges V) (v : B ⊆ D) (a : Aug G C B) : r ≤ B.card := by
    apply lo B (v.trans t)
    exact ⟨a.valid,by rw [← same B v]; exact a.gain,fun E z => by
      rw [← same E (z.1.trans v)]; exact a.minimal E z⟩
  have cd : C.card = M.card - (hit M A).card := card_sdiff_of_subset (hitSub _ _)
  have dd : D.card = F.card - A.card := card_sdiff_of_subset s
  have hb := card_le_card (hitSub M A)
  have ha := p.balance
  have step : D.card < F.card := by omega
  have recu := chargeAux (m.part l) (u.part t) next
  have sub : A ∪ (D \ C) ⊆ F \ M := by
    intro e z
    rcases mem_union.mp z with w|w
    · exact mem_sdiff.mpr ⟨s w,disjoint_left.mp (p.newEdges m) w⟩
    obtain ⟨j,k⟩ := mem_sdiff.mp w
    refine mem_sdiff.mpr ⟨t j,fun q => k (mem_sdiff.mpr ⟨q,fun y => ?_⟩)⟩
    obtain ⟨_,x,i,r⟩ := mem_filter.mp y
    exact disjoint_left.mp dis r (memV.mpr ⟨e,j,i⟩)
  have z := card_le_card sub
  have dj : Disjoint A D := disjoint_sdiff_self_right
  rw [card_union_of_disjoint (dj.mono_right sdiff_subset)] at z
  rw [show F.card-M.card = (D.card-C.card)+1 by omega,Nat.succ_mul]
  have := lo A s p
  omega
termination_by F.card

end TopEnd
