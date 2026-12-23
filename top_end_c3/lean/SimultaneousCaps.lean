module
public import Localization
public import Portion
public import Deficient

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {J Y Q D : Finset V} {C P : Edges V}

def ordinary (G : Edges V) (X : Finset V) := blocks (supported G) (Cset G X)
def componentCap (G M : Edges V) (J : Finset V) := best G (nu G) (inside M J)

theorem attainOverlap (G M : Edges V) :
    ∃ F, MaxM G F ∧ best G (nu G) M = (F ∩ M).card := by
  obtain ⟨N,n⟩ := maximum G
  obtain ⟨F,p,k⟩ := exists_mem_eq_sup ((matchings G).filter fun A => A.card = nu G)
    ⟨N,mem_filter.mpr ⟨memM.mpr n.toMatch,n.size⟩⟩ (fun A => (A ∩ M).card)
  exact ⟨F,⟨memM.mp (mem_filter.mp p).1,(mem_filter.mp p).2⟩,k⟩

theorem ordinaryApart (a : J ∈ ordinary G X) (b : K ∈ ordinary G X) (n : J ≠ K) :
    Disjoint J K :=
  disjoint_left.mpr fun _ i j => n (blockEqual (memBlocks.mp a) (memBlocks.mp b) i j)

theorem coattain (v : verts G ⊆ X) (c : C ⊆ ordinary G X) (a : M ⊆ G)
    (w : Simple G) (B : Edges V) (dis : ∀ J ∈ C, ∀ e ∈ B, ¬e ⊆ J) :
    ∃ F, MaxM G F ∧ best G (nu G) B ≤ (F ∩ B).card ∧
      ∀ J ∈ C, componentCap G M J ≤ (F ∩ inside M J).card := by
  induction C using Finset.induction_on with
  | empty =>
    obtain ⟨F,p,t⟩ := attainOverlap G B
    exact ⟨_,p,t.le,by simp⟩
  | @insert J C no ih =>
    have q := c (mem_insert_self _ _)
    obtain ⟨N,n,nb,r⟩ := ih ((subset_insert _ _).trans c) (fun _ i => dis _ (mem_insert_of_mem i))
    obtain ⟨L,l,e⟩ := attainOverlap G (inside M J)
    have m := productMax v (ordinaryClosed v q) n l
    refine ⟨_,m,nb.trans (card_le_card ?_),?_⟩
    · intro f i
      obtain ⟨u,t⟩ := mem_inter.mp i
      exact mem_inter.mpr ⟨mem_union_left _ (mem_sdiff.mpr ⟨u,fun k =>
        dis _ (mem_insert_self _ _) _ t (mem_filter.mp k).2⟩),t⟩
    intro K i
    rcases mem_insert.mp i with rfl|b
    · refine e.le.trans (card_le_card ?_)
      intro f i
      obtain ⟨u,t⟩ := mem_inter.mp i
      exact mem_inter.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨u,(mem_filter.mp t).2⟩),t⟩
    have sep := ordinaryApart q (c (mem_insert_of_mem b)) (fun e => no (e.symm ▸ b))
    refine (r K b).trans (card_le_card ?_)
    intro f i
    obtain ⟨u,t⟩ := mem_inter.mp i
    obtain ⟨x,p⟩ := card_pos.mp (show 0 < f.card by rw [w _ (a (mem_filter.mp t).1)]; decide)
    exact mem_inter.mpr ⟨mem_union_left _ (mem_sdiff.mpr ⟨u,fun j =>
      disjoint_left.mp sep ((mem_filter.mp j).2 p) ((mem_filter.mp t).2 p)⟩),t⟩

theorem totalCaps (g : Simple G) (v : verts G ⊆ X) (c : C ⊆ ordinary G X) (w : Witness G M h)
    (b : B ⊆ M) (dis : ∀ J ∈ C, ∀ e ∈ B, ¬e ⊆ J) :
    best G (nu G) B + ∑ J ∈ C, componentCap G M J ≤ h := by
  obtain ⟨F,f,p,q⟩ := coattain v c w.1.sub g B dis
  let R (J) := F ∩ inside M J
  have apart : (↑C : Set (Finset V)).PairwiseDisjoint R := by
    intro J i K j n
    exact (insideSeparated w.1 (ordinaryApart (c i) (c j) n)).mono
      inter_subset_right inter_subset_right
  have sep : Disjoint (F ∩ B) (C.biUnion R) := by
    apply disjoint_left.mpr
    intro e i j
    obtain ⟨J,k,t⟩ := mem_biUnion.mp j
    exact dis J k e (mem_inter.mp i).2 (mem_filter.mp (mem_inter.mp t).2).2
  have sub : F ∩ B ∪ C.biUnion R ⊆ F ∩ M := by
    intro e i
    rcases mem_union.mp i with j|j
    · exact mem_inter.mpr ⟨(mem_inter.mp j).1,b (mem_inter.mp j).2⟩
    obtain ⟨_,_,t⟩ := mem_biUnion.mp j
    exact mem_inter.mpr ⟨(mem_inter.mp t).1,(mem_filter.mp (mem_inter.mp t).2).1⟩
  have t := (card_le_card sub).trans ((bestGe f.toMatch f.size M).trans w.2.2)
  rw [card_union_of_disjoint sep,card_biUnion apart] at t
  exact (Nat.add_le_add p (sum_le_sum q)).trans t

theorem capScore (v : verts G ⊆ X) (j : J ∈ ordinary G X) (u : Exterior G X J Y) (M : Edges V) :
    Score (hub G J Y) J (inside M J) (componentCap G M J) := by
  intro F p
  obtain ⟨N,n,t⟩ := extendSaturated v (ordinaryClosed v j).1 (fun _ a => ordinaryPM v j a)
    ((filledPM v j u).mp p)
  exact (card_le_card (inter_subset_inter t (Subset.refl _))).trans (bestGe n.toMatch n.size _)

theorem capPositive (a : J ∈ active G M X h) : 1 ≤ componentCap G M J := by
  obtain ⟨e,i⟩ := card_pos.mp ((Nat.zero_le _).trans_lt (mem_filter.mp a).2)
  obtain ⟨j,t⟩ := mem_filter.mp i
  obtain ⟨m,p⟩ := mem_inter.mp j
  obtain ⟨_,F,f,r⟩ := mem_filter.mp p
  exact (card_pos.mpr ⟨e,mem_inter.mpr ⟨r,mem_filter.mpr ⟨m,t⟩⟩⟩).trans_le
    (bestGe f.toMatch f.size _)

def fixedPaid (G W C : Edges V) :=
  (W ∩ supported G).filter fun e => ∀ J ∈ C, ¬e ⊆ J

theorem paidCount (g : Simple G) (v : verts G ⊆ X) (w : Witness G M h)
    (cap : X.card-2*nu G ≤ k) :
    (fixedPaid G M (active G M X h)).card ≤ regionLimit k h + h*h := by
  let D := Dset G X ∪ Bset G X
  let A := M ∩ supported G
  let L := active G M X 0
  have mv := (vmono w.1.sub).trans v
  have s : fixedPaid G M (active G M X h) ⊆ inside M D ∪
      (L \ active G M X h).biUnion (inside A) := by
    intro e i
    obtain ⟨p,n⟩ := mem_filter.mp i
    obtain ⟨m,a⟩ := mem_inter.mp p
    by_cases b : e ⊆ D
    · exact mem_union_left _ (mem_filter.mpr ⟨m,b⟩)
    obtain ⟨x,u,z⟩ := not_subset.mp b
    obtain ⟨J,j,t⟩ := blockExists (supported G)
      (show x ∈ Cset G X from mem_sdiff.mpr ⟨mv (memV.mpr ⟨_,m,u⟩),z⟩)
    have sub : e ⊆ J := closedEdge ((vmono (filter_subset _ _)).trans v)
      (ordinaryClosed v j) (show Match (supported G) A from
        ⟨inter_subset_right,(w.1.part inter_subset_left).two,(w.1.part inter_subset_left).uniq⟩) p u t
    have r : e ∈ inside A J := mem_filter.mpr ⟨p,sub⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨J,mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨j,card_pos.mpr ⟨e,r⟩⟩,fun k => n J k sub⟩,r⟩)
  have bound : (inside M D).card ≤ regionLimit k h := by
    have t := (card_le_card (insideVerts M D)).trans (regionBound g v w cap)
    rw [(insidePart w.1 D).count] at t
    omega
  refine (card_le_card s).trans ((card_union_le _ _).trans
    (Nat.add_le_add bound (card_biUnion_le.trans ?_)))
  have u : (L \ active G M X h).card ≤ h := (card_le_card sdiff_subset).trans (activeCount v w.2.2 0)
  refine (sum_le_sum (g := fun _ => h) ?_).trans ?_
  · intro J j
    obtain ⟨l,n⟩ := mem_sdiff.mp j
    exact le_of_not_gt fun b => n (mem_filter.mpr ⟨(mem_filter.mp l).1,b⟩)
  rw [sum_const]
  exact Nat.mul_le_mul_right _ u

end C3
