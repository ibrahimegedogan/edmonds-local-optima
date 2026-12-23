module
public import GroupRewards

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {J Y Q D : Finset V} {C P : Edges V}
variable {O R I : Finset V} {Dg N Yg : Finset V → Edges V} {Uj Rj : Finset V → Finset V}

theorem mergeGroups (d : Disjoint J Y) (sub : R ⊆ J ∪ Y)
    (m : Match H B) (b : verts B ⊆ J ∩ R) {f : Finset V → Finset V}
    (inj : Set.InjOn f ↑B) (p : ∀ e ∈ B, f e ∈ blocks G Y ∧ e ∈ groupMenu G J R (f e))
    (c : obligatory G Y R ⊆ B.image f) :
    HasPM (forb G) ((R \ J) ∪ verts B) := by
  let D (Q) := B.filter fun e => f e = Q
  let T (Q) := Q ∩ R ∪ verts (D Q)
  have a (Q) (q : Q ∈ blocks G Y) : HasPM (forb G) (T Q) := by
    by_cases h : Q ∈ B.image f
    · obtain ⟨e,i,rfl⟩ := mem_image.mp h
      have eq : D (f e) = {e} := eq_singleton_iff_unique_mem.mpr
        ⟨mem_filter.mpr ⟨i,rfl⟩,fun _ t => inj (mem_filter.mp t).1 i (mem_filter.mp t).2⟩
      unfold T
      rw [eq,show verts ({e} : Edges V) = e by simp [verts]]
      obtain ⟨M,r⟩ := (mem_filter.mp (p e i).2).2.2
      exact ⟨_,r.1.mono (filter_subset _ _),r.2⟩
    have eq : D Q = ∅ := eq_empty_iff_forall_notMem.mpr fun e i =>
      h (mem_image.mpr ⟨e,(mem_filter.mp i).1,(mem_filter.mp i).2⟩)
    have t : HasPM (forb G) (Q ∩ R) := by
      by_contra no
      exact h (c (mem_filter.mpr ⟨q,no⟩))
    simpa [T,eq,verts] using t
  choose! L l using a
  have dv (Q) : verts (D Q) ⊆ J := (vmono (filter_subset _ _)).trans (b.trans inter_subset_left)
  have ds (Q) (q : Q ∈ blocks G Y) (S) (s : S ∈ blocks G Y) (n : Q ≠ S) :
      Disjoint (T Q) (T S) := by
    apply disjoint_left.mpr
    intro x i j
    rcases mem_union.mp i with u|u <;> rcases mem_union.mp j with w|w
    · exact n (blockEqual (memBlocks.mp q) (memBlocks.mp s) (mem_inter.mp u).1 (mem_inter.mp w).1)
    · exact disjoint_left.mp d (dv _ w) ((memBlocks.mp q).1.1 (mem_inter.mp u).1)
    · exact disjoint_left.mp d (dv _ u) ((memBlocks.mp s).1.1 (mem_inter.mp w).1)
    exact disjoint_left.mp (m.separate (filter_subset _ _) (filter_subset _ _)
      (disjoint_left.mpr fun _ i j => n ((mem_filter.mp i).2.symm.trans (mem_filter.mp j).2))) u w
  have eq : (blocks G Y).biUnion T = (R \ J) ∪ verts B := by
    ext x
    constructor
    · intro i
      obtain ⟨Q,q,h⟩ := mem_biUnion.mp i
      rcases mem_union.mp h with t|t
      · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_inter.mp t).2,disjoint_right.mp d
          ((memBlocks.mp q).1.1 (mem_inter.mp t).1)⟩)
      exact mem_union_right _ (vmono (filter_subset _ _) t)
    intro i
    rcases mem_union.mp i with t|t
    · obtain ⟨r,n⟩ := mem_sdiff.mp t
      obtain ⟨Q,q,z⟩ := blockExists G ((mem_union.mp (sub r)).resolve_left n)
      exact mem_biUnion.mpr ⟨_,q,mem_union_left _ (mem_inter.mpr ⟨z,r⟩)⟩
    obtain ⟨e,i,y⟩ := memV.mp t
    exact mem_biUnion.mpr ⟨_,(p _ i).1,mem_union_right _ (memV.mpr ⟨_,mem_filter.mpr ⟨i,rfl⟩,y⟩)⟩
  rw [← eq]
  exact ⟨_,mergeOn _ T L l ds⟩

theorem cellSound (v : verts G ⊆ X) (j : J ∈ ordinary G X) (u : Exterior G X J Y)
    (test : CellTest G J Y R k) : ∃ M, PM G R M ∧ best G (nu G) M ≤ k := by
  obtain ⟨sub,_,x,y,n,s,t⟩ := test
  obtain ⟨W,m,ok,pr⟩ := chainSound t
  obtain ⟨f,inj,p,c⟩ := groupAllocation v j u m s (card_pair n) pr
  let B := replaced G W J Y R
  let L := inside W (J ∩ R)
  have l := availablePart m s
  have b : B ⊆ L := filter_subset _ _
  obtain ⟨F,a⟩ := mergeGroups (disjoint_sdiff.mono_right u.sub) sub (l.1.part b)
    ((vmono b).trans l.2.subset) inj p c
  have subG : L \ B ⊆ G := by
    intro e i
    obtain ⟨r,h⟩ := mem_sdiff.mp i
    by_contra z
    exact h (mem_filter.mpr ⟨r,.inl z⟩)
  have d := l.1.part (show L \ B ⊆ L from sdiff_subset)
  have g : PM G ((J ∩ R) \ verts B) (L \ B) :=
    ⟨⟨subG,d.two,d.uniq⟩,by rw [complementVerts l.1 b,l.2]⟩
  have sep : Disjoint ((J ∩ R) \ verts B) (R \ J ∪ verts B) := by
    apply disjoint_left.mpr
    simp only [mem_sdiff,mem_inter,mem_union]
    tauto
  have r := joinPM g (show PM G (R \ J ∪ verts B) F from ⟨a.1.mono (filter_subset _ _),a.2⟩) sep
  have eq : ((J ∩ R) \ verts B) ∪ (R \ J ∪ verts B) = R := by
    have i : verts B ⊆ R := (vmono b).trans (l.2.subset.trans inter_subset_right)
    ext z
    simp only [mem_sdiff,mem_inter,mem_union]
    grind
  rw [eq] at r
  refine ⟨_,r,bestLe ?_⟩
  intro N q size
  have max : MaxM G N := ⟨q,size⟩
  refine (card_le_card ?_).trans (ok _ ((filledPM v j u).mpr (ordinaryPM v j max)))
  intro e i
  obtain ⟨ne,t⟩ := mem_inter.mp i
  rcases mem_union.mp t with h|h
  · obtain ⟨w,s⟩ := mem_filter.mp (mem_sdiff.mp h).1
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨ne,s.trans inter_subset_left⟩,w⟩
  exact ((mem_filter.mp (a.1.sub h)).2 ⟨_,max,ne⟩).elim

end C3
