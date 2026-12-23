module
public import LayoutExistence

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

theorem allInside (v : verts G ⊆ X) : inside G X = G :=
  filter_true_of_mem fun _ i _ j => v (memV.mpr ⟨_,i,j⟩)

theorem matchHoles (v : verts G ⊆ X) (m : Match G M) : PM G (X \ (X \ verts M)) M :=
  ⟨m,by have := (vmono m.sub).trans v; ext; simp; grind⟩

theorem dCross (v : verts G ⊆ X) (m : Match G M) (i : e ∈ boundary M (Dset G X)) :
    ∃ a ∈ Bset G X, ∃ b ∈ Dset G X, adj M a b ∧ e = {a,b} := by
  obtain ⟨b,h,a,n,t,rfl⟩ := crossPairIn m.two i
  have av := v (memV.mpr ⟨_,m.sub t.2,show a ∈ ({b,a} : Finset V) by simp⟩)
  have ag : adj G b a := ⟨t.1,m.sub t.2⟩
  exact ⟨a,mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_biUnion.mpr ⟨_,h,memNb.mpr ag⟩,av⟩,n⟩,
    _,h,adjSym t,pair_comm _ _⟩

theorem dCrossBound (v : verts G ⊆ X) (m : Match G M) :
    (boundary M (Dset G X)).card ≤ (Bset G X).card := by
  have sub : boundary M (Dset G X) ⊆ boundary M (Bset G X) := by
    intro e i
    obtain ⟨a,av,b,bv,t,rfl⟩ := dCross v m i
    exact mem_filter.mpr ⟨t.2,(pairCross t.1).mpr (.inl ⟨av,fun h => (mem_sdiff.mp h).2 bv⟩)⟩
  have h := shoreCount m (Bset G X)
  have := card_le_card (inter_subset_right : verts M ∩ Bset G X ⊆ Bset G X)
  have := card_le_card sub
  omega

theorem dPorts (v : verts G ⊆ X) (m : Match G M) :
    (∑ U ∈ blocks G (Dset G X), portsIn M (X \ verts M) U) =
      ((X \ verts M) ∩ Dset G X).card + (boundary M (Dset G X)).card := by
  have h := columnSum m ((vmono m.sub).trans v) (X \ Dset G X)
  have s : Dset G X ⊆ X := filter_subset _ _
  rw [show X \ (X \ Dset G X) = Dset G X by ext; simp; grind,
    complementBoundary m.two ((vmono m.sub).trans v)] at h
  simp only [portsIn,sum_add_distrib,columnPartition,h]

theorem dOdd (v : verts G ⊆ X) (m : Match G M) (i : U ∈ blocks G (Dset G X)) :
    portsIn M (X \ verts M) U % 2 = 1 := by
  have h := portIdentity (matchHoles v m)
    ((memBlocks.mp i).1.1.trans (show Dset G X ⊆ X from filter_subset _ _))
  have := fcParity (gallaiFC (memBlocks.mp i))
  omega

theorem dPortSlack {k : ℕ} (v : verts G ⊆ X) (m : Match G M) (sz : M.card + k = nu G)
    (i : U ∈ blocks G (Dset G X)) : portsIn M (X \ verts M) U ≤ 1 + 2*k := by
  let C := blocks G (Dset G X)
  have p (S) (j : S ∈ C) : 1 ≤ portsIn M (X \ verts M) S := by
    have := dOdd v m j; omega
  have l := sum_le_sum (s := C.erase U) (fun _ j => p _ (mem_erase.mp j).2)
  have h := sum_erase_add C (portsIn M (X \ verts M)) i
  have cnt := gallaiCount G X
  rw [allInside v] at cnt
  change C.card = _ at cnt
  have t := card_le_card (inter_subset_left : (X \ verts M) ∩ Dset G X ⊆ X \ verts M)
  rw [card_sdiff_of_subset ((vmono m.sub).trans v),m.count] at t
  have r := dCrossBound v m
  simp [card_erase_of_mem (show U ∈ C from i)] at l
  rw [show (∑ S ∈ C, portsIn M (X \ verts M) S) = _ from dPorts v m] at h
  omega

theorem exposedColumn (v : verts G ⊆ X) (i : U ∈ blocks G (Dset G X)) (h : x ∈ U)
    (p : PM G (U.erase x) F) : ∃ N, MaxM G N ∧ F ⊆ N := by
  have u := (memBlocks.mp i).1.1
  have s : U ⊆ X := u.trans (filter_subset _ _)
  obtain ⟨_,M,m,n⟩ := mem_filter.mp (u h)
  rw [allInside v] at m
  have le := dPortSlack (k := 0) v m.toMatch m.size i
  have z := card_pos.mpr (show ((X \ verts M) ∩ U).Nonempty from
    ⟨_,mem_inter.mpr ⟨mem_sdiff.mpr ⟨s h,n⟩,h⟩⟩)
  unfold portsIn at le
  have cl : boundary M U = ∅ := card_eq_zero.mp (by omega)
  have a := closedInside (matchHoles v m.toMatch) s cl
  have sub : inside M U ⊆ M := filter_subset _ _
  have uv : verts (inside M U) = U.erase x := by
    rw [a.2]
    apply eq_of_subset_of_card_le
    · intro y l
      obtain ⟨w,t⟩ := mem_sdiff.mp l
      exact mem_erase.mpr ⟨fun e => t (e.symm ▸ mem_sdiff.mpr ⟨s h,n⟩),w⟩
    rw [card_erase_of_mem h]
    have b := card_sdiff_add_card_inter U (X \ verts M)
    rw [inter_comm] at b
    omega
  have d : Disjoint (verts (M \ inside M U)) (verts F) := by
    rw [complementVerts m.toMatch sub,p.2,← uv]; exact sdiff_disjoint
  have q := m.part (show M \ inside M U ⊆ M from sdiff_subset)
  refine ⟨_,⟨q.merge p.1 d,?_⟩,subset_union_right⟩
  rw [card_union_of_disjoint (disjointEdges q d),card_sdiff_of_subset sub]
  have b := a.1.count
  rw [uv,← p.2,p.1.count] at b
  have := card_le_card sub
  have := m.size
  omega

theorem globalColumnNine (v : verts G ⊆ X) (w : good G M)
    (i : U ∈ blocks G (Dset G X)) : U.card ≤ 9 := by
  have l : Low G (inside M U) U := by
    intro x h F f
    obtain ⟨N,n,t⟩ := exposedColumn v i h f
    exact (card_le_card (inter_subset_inter t (show inside M U ⊆ M from filter_subset _ _))).trans
      ((bestGe n.toMatch n.size M).trans w.2.2)
  have u := (memBlocks.mp i).1.1.trans (show Dset G X ⊆ X from filter_subset _ _)
  have a := portIdentity (matchHoles v w.1) u
  have b := dPortSlack v w.1 w.2.1 i
  have o := dOdd v w.1 i
  have r := w.1.part (show inside M U ⊆ M from filter_subset _ _)
  have s : verts (inside M U) ⊆ U := by
    intro x h; obtain ⟨_,j,k⟩ := memV.mp h; exact (mem_filter.mp j).2 k
  have h : (U \ verts (inside M U)).card = 1 ∨ (U \ verts (inside M U)).card = 3 := by
    rw [card_sdiff_of_subset s,r.count]; omega
  rcases h with h|h
  · obtain ⟨x,k⟩ := card_eq_one.mp h
    have xv := (mem_sdiff.mp (k.symm ▸ mem_singleton_self x : x ∈ U \ verts (inside M U))).1
    have eq : verts (inside M U) = U.erase x := by
      rw [← insideDel,← k]; ext; simp; grind
    exact (singleHole l xv ⟨r,eq⟩).trans (by decide)
  exact (threeHoles (gallaiFC (memBlocks.mp i)) r s l h).2

end General
