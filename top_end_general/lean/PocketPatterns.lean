module
public import Hub

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {J Y Q Z D I : Finset V} {P H C : Edges V}

abbrev hub (G : Edges V) (J Y : Finset V) := filled G J (blocks G Y)

def Pattern (G : Edges V) (J Q Z D : Finset V) :=
  D ⊆ portSet G J Q ∧ HasPM (touching (forb G) Q) ((Q \ Z) ∪ D)

def RealInside (G : Edges V) (J Y Z : Finset V) (M : Edges V) :=
  PM G ((J ∪ Y) \ Z) M ∧
  (∀ e ∈ M, Allowed G e → e ⊆ J) ∧
  ScoreOne (hub G J Y) J (inside M J) ∧ 2 ≤ ((inside M J).filter (Allowed G)).card

theorem evenPairs (s : S ⊆ T) (o : S.card % 2 = 0) : HasPM (clique T) S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases z : S = ∅
    · exact ⟨_,blank _,by simp [verts,z]⟩
    have := card_pos.mpr (ne_empty_iff_nonempty.mp z)
    obtain ⟨a,i⟩ := ne_empty_iff_nonempty.mp z
    obtain ⟨b,j,n⟩ := exists_mem_ne (by omega : 1 < S.card) a
    have r : ({a,b} : Finset V) ⊆ S := by simp [insert_subset_iff,i,j]
    have eq := card_sdiff_of_subset r
    rw [card_pair n.symm] at eq
    obtain ⟨F,f⟩ := ih (S \ {a,b}) ⟨sdiff_subset,fun u =>
      (mem_sdiff.mp (u i)).2 (by simp)⟩ (sdiff_subset.trans s) (by omega)
    exact ⟨_,pmInsert ⟨n.symm,mem_powersetCard.mpr ⟨r.trans s,card_pair n.symm⟩⟩ i j f⟩

theorem patternPair (p : Pattern G J Q Z D) (q : HasPM G Q) (d : Disjoint J Q) :
    ∃ E ⊆ D, ∃ B, PM (clique (portSet G J Q)) (D \ E) B ∧ E.card ≤ (Z ∩ Q).card := by
  have s : D ⊆ J := p.1.trans (filter_subset _ _)
  have t := pmEven p.2
  rw [card_union_of_disjoint ((d.symm.mono_left sdiff_subset).mono_right s)] at t
  have := pmEven q
  have eq := card_sdiff_add_card_inter Q Z
  rw [inter_comm] at eq
  obtain ⟨E,l,k⟩ := exists_subset_card_eq (s := D) (n := min D.card (Z ∩ Q).card) (min_le_left _ _)
  have o : (D \ E).card % 2 = 0 := by rw [card_sdiff_of_subset l]; omega
  obtain ⟨B,b⟩ := evenPairs (sdiff_subset.trans p.1) o
  exact ⟨E,l,B,b,by omega⟩

def usedPorts (M : Edges V) (J Q : Finset V) := verts (touching M Q) ∩ J

theorem touchSubset (M : Edges V) (Q : Finset V) : touching M Q ⊆ M := filter_subset _ _

theorem pocketEdge (m : RealInside G J Y Z M) (d : Disjoint J Y) (c : Q ∈ blocks G Y)
    (i : e ∈ touching M Q) : e ⊆ J ∪ Q ∧ e ∈ touching (forb G) Q := by
  obtain ⟨j,h⟩ := mem_filter.mp i
  obtain ⟨x,l,t⟩ := not_disjoint_iff.mp h
  have y := (memBlocks.mp c).1.1 t
  refine ⟨?_,mem_filter.mpr ⟨mem_filter.mpr ⟨m.1.1.sub j,fun a =>
    disjoint_left.mp d (m.2.1 e j a l) y⟩,h⟩⟩
  intro z u
  rcases mem_union.mp (mem_sdiff.mp (m.1.2.subset (memV.mpr ⟨_,j,u⟩))).1 with b|b
  · exact mem_union_left _ b
  apply mem_union_right
  by_cases a : x = z
  · exact a ▸ t
  have eq : ({x,z} : Finset V) = e := eq_of_subset_of_card_le
    (by simp [insert_subset_iff,l,u]) (by rw [m.1.1.two _ j,card_pair a])
  exact (memBlocks.mp c).1.2 _ t _ b ⟨a,eq.symm ▸ m.1.1.sub j⟩

theorem portPattern (m : RealInside G J Y Z M) (d : Disjoint J Y) (c : Q ∈ blocks G Y) :
    Pattern G J Q Z (usedPorts M J Q) := by
  have sub := touchSubset M Q
  have a := m.1.1.part sub
  constructor
  · intro x t
    obtain ⟨u,j⟩ := mem_inter.mp t
    obtain ⟨e,l,h⟩ := memV.mp u
    obtain ⟨y,k,g⟩ := not_disjoint_iff.mp (mem_filter.mp l).2
    have n : x ≠ y := fun r => disjoint_left.mp d (r ▸ j) ((memBlocks.mp c).1.1 g)
    have eq : ({x,y} : Finset V) = e := eq_of_subset_of_card_le
      (by simp [insert_subset_iff,h,k]) (by rw [a.two _ l,card_pair n])
    exact mem_filter.mpr ⟨j,_,g,n,eq.symm ▸ a.sub l⟩
  refine ⟨_,⟨fun _ l => (pocketEdge m d c l).2,a.two,a.uniq⟩,?_⟩
  ext x
  constructor
  · intro i
    obtain ⟨e,l,h⟩ := memV.mp i
    rcases mem_union.mp ((pocketEdge m d c l).1 h) with b|b
    · exact mem_union_right _ (mem_inter.mpr ⟨i,b⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨b,(mem_sdiff.mp
      (m.1.2.subset (vmono sub i))).2⟩)
  intro i
  rcases mem_union.mp i with b|b
  · obtain ⟨j,t⟩ := mem_sdiff.mp b
    obtain ⟨e,l,h⟩ := memV.mp (m.1.2.symm.subset
      (mem_sdiff.mpr ⟨mem_union_right _ ((memBlocks.mp c).1.1 j),t⟩))
    exact memV.mpr ⟨_,mem_filter.mpr ⟨l,not_disjoint_iff.mpr ⟨_,h,j⟩⟩,h⟩
  exact (mem_inter.mp b).1

theorem portDisjoint (m : RealInside G J Y Z M) (d : Disjoint J Y)
    (i : S ∈ blocks G Y) (j : T ∈ blocks G Y) (n : S ≠ T) :
    Disjoint (usedPorts M J S) (usedPorts M J T) := by
  apply disjoint_left.mpr
  intro x h k
  obtain ⟨e,l,r⟩ := memV.mp (mem_inter.mp h).1
  obtain ⟨f,u,v⟩ := memV.mp (mem_inter.mp k).1
  have eq := m.1.1.uniq (touchSubset _ _ l) (touchSubset _ _ u) r v
  subst f
  obtain ⟨y,a,b⟩ := not_disjoint_iff.mp (mem_filter.mp u).2
  have yS := (mem_union.mp ((pocketEdge m d i l).1 a)).resolve_left
    (fun t => disjoint_left.mp d t ((memBlocks.mp j).1.1 b))
  exact n (blockEqual (memBlocks.mp i) (memBlocks.mp j) yS b)

theorem portCover (m : RealInside G J Y Z M) (d : Disjoint J Y) :
    (J \ Z) = verts (inside M J) ∪ (blocks G Y).biUnion (usedPorts M J) ∧
    Disjoint (verts (inside M J)) ((blocks G Y).biUnion (usedPorts M J)) := by
  have one (x) (h : x ∈ (blocks G Y).biUnion (usedPorts M J)) :
      x ∈ J \ Z ∧ x ∉ verts (inside M J) := by
    obtain ⟨Q,c,t⟩ := mem_biUnion.mp h
    obtain ⟨a,b⟩ := mem_inter.mp t
    refine ⟨mem_sdiff.mpr ⟨b,(mem_sdiff.mp (m.1.2.subset (vmono (touchSubset _ _) a))).2⟩,?_⟩
    intro l
    obtain ⟨e,i,j⟩ := memV.mp a
    obtain ⟨f,u,v⟩ := memV.mp l
    obtain ⟨y,h,k⟩ := not_disjoint_iff.mp (mem_filter.mp i).2
    have eq := m.1.1.uniq (touchSubset _ _ i) (mem_filter.mp u).1 j v
    exact disjoint_left.mp d ((mem_filter.mp u).2 (eq ▸ h)) ((memBlocks.mp c).1.1 k)
  refine ⟨?_,disjoint_left.mpr fun _ i j => (one _ j).2 i⟩
  ext x
  constructor
  · intro a
    obtain ⟨h,k⟩ := mem_sdiff.mp a
    obtain ⟨e,i,j⟩ := memV.mp (m.1.2.symm.subset (mem_sdiff.mpr ⟨mem_union_left _ h,k⟩))
    by_cases s : e ⊆ J
    · exact mem_union_left _ (memV.mpr ⟨_,mem_filter.mpr ⟨i,s⟩,j⟩)
    obtain ⟨y,u,n⟩ := not_subset.mp s
    have v := (mem_union.mp (mem_sdiff.mp (m.1.2.subset (memV.mpr ⟨_,i,u⟩))).1).resolve_left n
    obtain ⟨Q,c,t⟩ := blockExists G v
    exact mem_union_right _ (mem_biUnion.mpr ⟨Q,c,mem_inter.mpr ⟨memV.mpr
      ⟨_,mem_filter.mpr ⟨i,not_disjoint_iff.mpr ⟨_,u,t⟩⟩,j⟩,h⟩⟩)
  intro h
  rcases mem_union.mp h with a|a
  · exact mem_sdiff.mpr ⟨insideVerts _ _ a,(mem_sdiff.mp
      (m.1.2.subset (vmono (filter_subset _ _) a))).2⟩
  exact (one _ a).1

end General
