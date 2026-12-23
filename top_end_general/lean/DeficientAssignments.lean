module
public import DeficientColumns

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {C : Edges V}

theorem subColumns (s : C ⊆ blocks G X) :
    Closed G X (verts C) ∧ blocks G (verts C) = C := by
  have v := (vmono s).trans (blockUnion G X).subset
  have h (U) (i : U ∈ C) : U ∈ blocks G (verts C) := by
    have b := memBlocks.mp (s i)
    exact memBlocks.mpr ⟨⟨fun _ j => memV.mpr ⟨_,i,j⟩,fun x l y k =>
      b.1.2 x l y (v k)⟩,b.2⟩
  refine ⟨⟨v,?_⟩,Subset.antisymm ?_ (fun U => h U)⟩
  · intro x i y j a
    obtain ⟨U,k,l⟩ := memV.mp i
    exact memV.mpr ⟨_,k,(memBlocks.mp (s k)).1.2 _ l _ j a⟩
  intro U i
  obtain ⟨x,j⟩ := (memBlocks.mp i).2.1
  obtain ⟨T,k,l⟩ := memV.mp ((memBlocks.mp i).1.1 j)
  rw [blockEqual (memBlocks.mp i) (memBlocks.mp (h T k)) j l]
  exact k

theorem assignedMax (v : verts G ⊆ X) (s : C ⊆ blocks G (Dset G X))
    (cnt : C.card = (Bset G X).card) (p : PM G (Bset G X ∪ verts C) F) :
    ∃ N, MaxM G N ∧ F ⊆ N := by
  let R := Bset G X
  let Y := X \ R
  let J := Y \ verts C
  obtain ⟨N,n⟩ := maximum (inside G Y)
  have cl := closedRest (closedTrans (closedD G X) (subColumns s).1)
  obtain ⟨A,m,eq⟩ := restrictClosed n.toMatch cl
  change verts A = verts N ∩ J at eq
  have d : Disjoint (verts A) (verts F) := by
    rw [eq,p.2]; apply disjoint_left.mpr
    intro x j h
    obtain ⟨l,b⟩ := mem_sdiff.mp (mem_inter.mp j).2
    exact (mem_union.mp h).elim (mem_sdiff.mp l).2 b
  have a := m.merge p.1 d
  let H := X \ verts (A ∪ F)
  have hole (x) (i : x ∈ H) :
      x ∈ Dset G X ∧ x ∉ verts C ∧ x ∉ verts N := by
    obtain ⟨j,k⟩ := mem_sdiff.mp i
    rw [joinVerts,eq,p.2] at k
    have l : x ∉ R := fun z => k (mem_union_right _ (mem_union_left _ z))
    have t : x ∉ verts C := fun z => k (mem_union_right _ (mem_union_right _ z))
    have y : x ∈ Y := mem_sdiff.mpr ⟨j,l⟩
    have u : x ∉ verts N := fun z => k (mem_union_left _
      (mem_inter.mpr ⟨z,mem_sdiff.mpr ⟨y,t⟩⟩))
    exact ⟨(stripRows G X).1.subset (mem_filter.mpr ⟨y,_,n,u⟩),t,u⟩
  have ex (x) (i : x ∈ H) := blockExists G (hole x i).1
  choose f q z using ex
  let L := blocks G (Dset G X) \ C
  let u (i : H) : L := ⟨f _ i.2,mem_sdiff.mpr ⟨q _ i.2,
    fun h => (hole _ i.2).2.1 (memV.mpr ⟨_,h,z _ i.2⟩)⟩⟩
  have inj : Function.Injective u := by
    intro i j l
    have e : f _ i.2 = f _ j.2 := congrArg Subtype.val l
    have b := memBlocks.mp (q _ i.2)
    have sub := b.1.1.trans (stripRows G X).1.symm.subset
    exact Subtype.ext (by_contra fun ne => (hole _ j.2).2.2
      (blockSingle b.2 sub n (z _ i.2) (hole _ i.2).2.2
        (mem_erase.mpr ⟨Ne.symm ne,e.symm ▸ z _ j.2⟩)))
  have bound := Fintype.card_le_of_injective u inj
  simp only [Fintype.card_coe,H,L,card_sdiff_of_subset s,cnt,gallaiCount,allInside v,
    card_sdiff_of_subset ((vmono a.sub).trans v),a.count] at bound
  obtain ⟨P,h⟩ := maximum G
  have k := card_le_card ((vmono h.sub).trans v)
  rw [h.count,h.size] at k
  exact ⟨_,⟨a,le_antisymm a.le (by omega)⟩,subset_union_right⟩

theorem realizeRows (v : verts G ⊆ X) (m : Match G M)
    (f : ↥(Bset G X) → Finset V) (inj : Function.Injective f)
    (h : ∀ i, f i ∈ blocks G (Dset G X) ∧ Contact G i.val (f i)) :
    ∃ N, MaxM G N ∧ ∀ i : ↥(Bset G X), Contact M i.val (f i) → ∃ y ∈ f i, adj M i.val y ∧ adj N i.val y := by
  let C := univ.image f
  have sub : C ⊆ blocks G (Dset G X) := image_subset_iff.mpr fun i _ => (h i).1
  have cnt : C.card = (Bset G X).card := by
    unfold C; rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  have eq : C = blocks G ((Bset G X ∪ verts C) \ Bset G X) := by
    have z : (Bset G X ∪ verts C) \ Bset G X = verts C := by
      have u := (subColumns sub).1.1.trans (closedD G X).1
      ext; simp; grind
    rw [z,(subColumns sub).2]
  obtain ⟨F,p,a⟩ := realizeContacts subset_union_left eq cnt
    (fun _ t => gallaiFC (memBlocks.mp (sub t))) f inj
    (fun i => ⟨mem_image_of_mem _ (mem_univ i),(h i).2⟩) M m
  obtain ⟨N,n,k⟩ := assignedMax v sub cnt p
  refine ⟨N,n,fun i t => ?_⟩
  obtain ⟨y,j,b,d⟩ := (a i t).2
  exact ⟨_,j,b,d.1,k d.2⟩

end General
