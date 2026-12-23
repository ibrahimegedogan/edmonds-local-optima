module
public import ZoneGroups

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {J Y Q D : Finset V} {C P : Edges V}
variable {O R I : Finset V} {Dg N Yg : Finset V → Edges V} {Uj Rj : Finset V → Finset V}

theorem cellComplete (g : Simple G) (v : verts G ⊆ X) (w : Witness G M h)
    (j : J ∈ active G M X h) (u : Exterior G X J (Uj J)) :
    CellTest G J (Uj J) (zone G M (active G M X h) Uj J) (componentCap G M J) := by
  let C := active G M X h
  let Y := Uj J
  let R := zone G M C Uj J
  let L := inside M (J ∪ Y)
  let D := usedPorts L J
  let Z := loss M (J ∪ Y)
  let O := obligatory G Y R
  let T := blocks G Y
  have c : C ⊆ ordinary G X := filter_subset _ _
  have d : Disjoint J Y := disjoint_sdiff.mono_right u.sub
  obtain ⟨two,p⟩ := fullActive v w j u
  obtain ⟨E,W,Bq,s,m,ok,eq,bp⟩ := projectFull v (c j) u sdiff_subset two p
  change Special G J Y Z E at s
  have direct : Disjoint Z R := by
    apply disjoint_left.mpr
    intro x a b
    obtain ⟨e,i,l⟩ := memV.mp (mem_filter.mp b).1
    exact (mem_sdiff.mp a).2 (memV.mpr ⟨_,mem_filter.mpr ⟨(mem_sdiff.mp i).1,
      (zoneTracks w.1 j _ i _ l b).trans (zoneSub _ _ _ _ _)⟩,l⟩)
  have empty (Q) (a : Q ∈ clearPockets G M J Y C) : E Q = ∅ := by
    obtain ⟨q,r,_⟩ := clearProperties a
    apply card_eq_zero.mp
    rw [s.holes Q q,disjoint_iff_inter_eq_empty.mp r,card_empty]
  have holes : exposed G J Y Z E ⊆ J \ R := by
    intro x i
    refine mem_sdiff.mpr ⟨s.sub i,?_⟩
    rcases mem_union.mp i with b|b
    · exact disjoint_left.mp direct (mem_inter.mp b).2
    obtain ⟨Q,q,t⟩ := mem_biUnion.mp b
    by_cases a : Q ∈ clearPockets G M J Y C
    · exact (notMem_empty _ (empty _ a ▸ t)).elim
    have z := zoneGroup v w.1 c j u q
    rw [ite_eq_right a] at z
    exact disjoint_left.mp z.2 ((bp _ q).1 t)
  have bw (Q) (q : Q ∈ T) : Bq Q ⊆ W := by
    rw [eq]
    exact fun _ i => mem_union_right _ (mem_biUnion.mpr ⟨_,q,i⟩)
  have cls (Q) (q : Q ∈ T) (e) (i : e ∈ Bq Q) : e ⊆ portSet G J Q :=
    (mem_powersetCard.mp ((bp Q q).2.1.sub i)).1
  have single (Q) (q : Q ∈ T) (e) (i : e ∈ Bq Q) : Bq Q = {e} := by
    apply eq_singleton_iff_unique_mem.mpr
    exact ⟨i,fun f t => portPairUnique v (c j) u s m q (bw _ q t) (bw _ q i)
      (cls _ q _ t) (cls _ q _ i)⟩
  have vertsQ (Q) (a : Q ∈ clearPockets G M J Y C) : verts (Bq Q) = D Q := by
    rw [(bp Q (clearProperties a).1).2.2,empty _ a,sdiff_empty]
  have opt (Q) (a : Q ∈ clearPockets G M J Y C) (e) (i : e ∈ Bq Q) :
      e ∈ groupMenu G J R Q := by
    have q := (clearProperties a).1
    have r := zoneGroup v w.1 c j u q
    rw [ite_eq_left a] at r
    have t := vertsQ Q a
    rw [single Q q e i,show verts ({e} : Edges V) = e by simp [verts]] at t
    refine mem_filter.mpr ⟨(bp Q q).2.1.sub i,?_⟩
    rw [t]
    exact r
  have sel : PM (available G J Y R) (J \ exposed G J Y Z E) W := by
    refine ⟨⟨?_,m.1.two,m.1.uniq⟩,m.2⟩
    intro e i
    have l := i
    rw [eq] at l
    rcases mem_union.mp l with b|b
    · obtain ⟨t,k⟩ := mem_filter.mp b
      have a := (mem_filter.mp t).1
      have z : e ∈ rest G M C Uj := mem_sdiff.mpr ⟨a,fun f => lockAvoid w.1 c j f k⟩
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨w.1.sub a,
        subset_inter k (fun _ r => coreZone c j (memV.mpr ⟨_,z,r⟩) (k r))⟩))
    obtain ⟨Q,q,t⟩ := mem_biUnion.mp b
    by_cases a : Q ∈ clearPockets G M J Y C
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,q,opt _ a _ t⟩)
    have r := zoneGroup v w.1 c j u q
    rw [ite_eq_right a] at r
    refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨m.1.sub i,?_⟩))
    intro x k
    have z : x ∈ verts (Bq Q) := memV.mpr ⟨_,t,k⟩
    rw [(bp Q q).2.2] at z
    exact mem_sdiff.mpr ⟨(mem_filter.mp (cls _ q _ t k)).1,disjoint_left.mp r.2 (mem_sdiff.mp z).1⟩
  have mandatory (Q) (i : Q ∈ O) : Q ∈ clearPockets G M J Y C ∧ (Bq Q).Nonempty := by
    obtain ⟨q,n⟩ := mem_filter.mp i
    have z := zoneGroup v w.1 c j u q
    by_cases a : Q ∈ clearPockets G M J Y C
    · rw [ite_eq_left a] at z
      refine ⟨a,?_⟩
      by_contra no
      have t := z.2
      change HasPM _ ((Q ∩ R) ∪ D Q) at t
      rw [← vertsQ Q a,not_nonempty_iff_eq_empty.mp no,show verts (∅ : Edges V) = ∅ by
        simp [verts],union_empty] at t
      exact n (jointEmpty.mp t)
    rw [ite_eq_right a] at z
    apply (n ?_).elim
    rw [z.1]
    exact ⟨∅,⟨empty_subset _,by simp,by simp⟩,by simp [verts]⟩
  obtain ⟨x,y,n,l⟩ := card_eq_two.mp s.two
  rw [l] at holes sel
  refine ⟨zoneSub _ _ _ _ _,fun Q q => activePorts v (c j) u q m s.two ok,x,y,n,holes,?_⟩
  have sub := holes.trans sdiff_subset
  apply (elementaryTestGeneral (capPositive j) (filledSimple g J (blocks G Y)) (insideVerts _ _)
    (filledElementary v (c j) u) (sub (mem_insert_self _ _)) (sub (by simp)) n
    (availableSub _ _ _ _) _ _).mpr
  refine ⟨W,sel,ok,?_⟩
  choose e be using fun Q i => (mandatory Q i).2
  rw [rewardCount,← card_attach (s := obligatory _ _ _)]
  apply card_le_card_of_injOn (fun i => e i.val i.2)
  · intro i _
    exact mem_inter.mpr ⟨bw _ (mem_filter.mp i.2).1 (be _ i.2),
      mem_biUnion.mpr ⟨_,i.2,opt _ (mandatory _ i.2).1 _ (be _ i.2)⟩⟩
  intro i _ k _ r
  apply Subtype.ext
  dsimp only at r
  by_contra ne
  have a := (mem_filter.mp i.2).1
  have b := (mem_filter.mp k.2).1
  have dis := fullPortDisjoint p d a b ne
  have cut : Disjoint (verts (Bq i.val)) (verts (Bq k.val)) := by
    rw [(bp _ a).2.2,(bp _ b).2.2]
    exact dis.mono sdiff_subset sdiff_subset
  exact disjoint_left.mp (disjointEdges (bp _ a).2.1 cut) (be _ i.2) (r.symm ▸ be _ k.2)

end C3
