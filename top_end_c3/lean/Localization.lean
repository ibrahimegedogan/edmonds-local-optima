module
public import VectorDP

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

variable {J Y Q D : Finset V} {C : Edges V}

theorem cutBalance (v : verts G ⊆ X) (p : HasPM G X) (s : J ⊆ X)
    (h : Exterior G X J Y) (m : Match G M) (holes : (X \ verts M).card = 2)
    (ok : Score G X A k) (many : k < (A ∩ inside M J).card) :
    (boundary M (J ∪ Y)).card ≤ 2 ∧
    ((X \ (J ∪ Y)) \ verts M).card = (boundary M (J ∪ Y)).card ∧
    2*(inside M (J ∪ Y)).card + 2 = (J ∪ Y).card := by
  let U := J ∪ Y
  have sub : U ⊆ X := union_subset s (h.sub.trans sdiff_subset)
  have mv := (vmono m.sub).trans v
  rw [card_sdiff_of_subset mv,m.count] at holes
  obtain ⟨N,n⟩ := maximum G
  have ev := pmEven (show HasPM G U from ⟨_,exteriorFull h n⟩)
  have size := (maxPM (by rw [allInside v]; exact n : MaxM (inside G X) N) p).2
  have maxSize := n.count
  rw [n.size,size] at maxSize
  have t := h.bound M m
  rw [card_sdiff_of_subset (show inside M (J ∪ Y) ⊆ M from filter_subset _ _)] at t
  have b := insidePart m U
  have le := card_le_card (insideVerts M U)
  rw [b.count] at le
  have ne : 2*(inside M U).card ≠ U.card := by
    intro eq
    obtain ⟨F,f,k⟩ := extendSaturated v sub (fun _ t => exteriorFull h t)
      (show PM G U (inside M U) from
        ⟨b,eq_of_subset_of_card_le (insideVerts _ _) (by rw [b.count,eq])⟩)
    have pm := maxPM (by rw [allInside v]; exact f : MaxM (inside G X) F) p
    have incl : inside M J ⊆ F := fun _ l => k (mem_filter.mpr
      ⟨(mem_filter.mp l).1,(mem_filter.mp l).2.trans subset_union_left⟩)
    exact many.not_ge ((card_le_card (show A ∩ inside M J ⊆ F ∩ A from fun _ r =>
      mem_inter.mpr ⟨incl (mem_inter.mp r).2,(mem_inter.mp r).1⟩)).trans (ok F pm))
  have incidence := shoreCount m U
  have lim := card_le_card (inter_subset_right : verts M ∩ U ⊆ U)
  have eq : (X \ U) \ verts M = X \ (U ∪ verts M) := by ext; simp; tauto
  have count := card_union_add_card_inter U (verts M)
  rw [inter_comm,m.count] at count
  unfold U at *
  rw [eq,card_sdiff_of_subset (union_subset sub mv)]
  omega


def active (G W : Edges V) (X : Finset V) (h : ℕ) :=
  (blocks (supported G) (Cset G X)).filter fun J => h < (inside (W ∩ supported G) J).card

theorem activeCount (v : verts G ⊆ X) (ok : best G (nu G) W ≤ h) (k : ℕ) :
    (active G W X k).card ≤ h := by
  let P := (matchings G).filter (fun F => F.card = nu G)
  obtain ⟨N,n⟩ := maximum G
  obtain ⟨M,p,b⟩ := exists_max_image P (fun F => (F ∩ W).card)
    ⟨N,mem_filter.mpr ⟨memM.mpr n.toMatch,n.size⟩⟩
  have m : MaxM G M := ⟨memM.mp (mem_filter.mp p).1,(mem_filter.mp p).2⟩
  have meet (J) (i : J ∈ active G W X k) : ∃ e ∈ M ∩ W, e ⊆ J := by
    obtain ⟨c,l⟩ := mem_filter.mp i
    obtain ⟨e,t⟩ := card_pos.mp (Nat.zero_le k |>.trans_lt l)
    obtain ⟨a,u⟩ := mem_filter.mp t
    obtain ⟨j,r⟩ := mem_inter.mp a
    obtain ⟨_,F,f,d⟩ := mem_filter.mp r
    by_contra no
    have z := productMax v (ordinaryClosed v c) m f
    have sub : M ∩ W ⊂ ((M \ inside M J) ∪ inside F J) ∩ W := by
      refine ⟨fun e i => mem_inter.mpr ⟨mem_union_left _ (mem_sdiff.mpr
        ⟨(mem_inter.mp i).1,fun w => no ⟨e,i,(mem_filter.mp w).2⟩⟩),(mem_inter.mp i).2⟩,?_⟩
      exact fun q => no ⟨e,q (mem_inter.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨d,u⟩),j⟩),u⟩
    exact (card_lt_card sub).not_ge (b _ (mem_filter.mpr ⟨memM.mpr z.toMatch,z.size⟩))
  choose! e a u using meet
  refine le_trans ?_ ((bestGe m.toMatch m.size W).trans ok)
  apply card_le_card_of_injOn e a
  intro J i K j r
  have d := m.two _ (mem_inter.mp (a J i)).1
  obtain ⟨x,t⟩ := card_pos.mp (show 0 < (e J).card by omega)
  exact blockEqual (memBlocks.mp (mem_filter.mp i).1) (memBlocks.mp (mem_filter.mp j).1)
    (u J i t) (u K j (r ▸ t))

theorem ordinaryBalance (v : verts G ⊆ X) (w : Witness G M h) (j : J ∈ active G M X h)
    (u : Exterior G X J Y) :
    (boundary M (J ∪ Y)).card ≤ 2 ∧
    ((X \ (J ∪ Y)) \ verts M).card = (X.card - 2*nu G) + (boundary M (J ∪ Y)).card ∧
    2*(inside M (J ∪ Y)).card + 2 = (J ∪ Y).card := by
  obtain ⟨c,many⟩ := mem_filter.mp j
  let U := J ∪ Y
  have sub : U ⊆ X := union_subset (ordinaryClosed v c).1 (u.sub.trans sdiff_subset)
  have mv := (vmono w.1.sub).trans v
  obtain ⟨N,n⟩ := maximum G
  have ev := pmEven (show HasPM G U from ⟨_,exteriorFull u n⟩)
  have t := u.bound M w.1
  rw [card_sdiff_of_subset (show inside M (J ∪ Y) ⊆ M from filter_subset _ _)] at t
  have b := insidePart w.1 U
  have le := card_le_card (insideVerts M U)
  rw [b.count] at le
  have ne : 2*(inside M U).card ≠ U.card := by
    intro eq
    obtain ⟨F,f,k⟩ := extendSaturated v sub (fun _ t => exteriorFull u t)
      (show PM G U (inside M U) from
        ⟨b,eq_of_subset_of_card_le (insideVerts _ _) (by rw [b.count,eq])⟩)
    have inc : inside (M ∩ supported G) J ⊆ F ∩ M := by
      intro e l
      obtain ⟨p,s⟩ := mem_filter.mp l
      have a := (mem_inter.mp p).1
      exact mem_inter.mpr ⟨k (mem_filter.mpr ⟨a,s.trans subset_union_left⟩),a⟩
    exact many.not_ge ((card_le_card inc).trans ((bestGe f.toMatch f.size M).trans w.2.2))
  have incidence := shoreCount w.1 U
  have lim := card_le_card (inter_subset_right : verts M ∩ U ⊆ U)
  have eq : (X \ U) \ verts M = X \ (U ∪ verts M) := by ext; simp; tauto
  have count := card_union_add_card_inter U (verts M)
  rw [inter_comm,w.1.count] at count
  have size := w.2.1
  have bound := card_le_card ((vmono n.sub).trans v)
  rw [n.count,n.size] at bound
  unfold U at *
  rw [eq,card_sdiff_of_subset (union_subset sub mv)]
  omega

theorem activePorts (v : verts G ⊆ X) (c : J ∈ blocks (supported G) (Cset G X))
    (u : Exterior G X J Y) (q : Q ∈ blocks G Y)
    (w : PM (hub G J Y) (J \ Z) W) (z : Z.card = 2) (ok : Score (hub G J Y) J W h) :
    (portSet G J Q).card ≤ 3*h+2 := by
  by_cases ne : (portSet G J Q).Nonempty
  · obtain ⟨a,i⟩ := ne
    exact (card_le_card (coveredPorts v c u q i)).trans
      (rowBound (filledElementary v c u) (mem_filter.mp i).1 w z ok)
  simp [not_nonempty_iff_eq_empty.mp ne]

end C3
