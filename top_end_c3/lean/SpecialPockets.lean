module
public import Localization

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

variable {J Y Q D : Finset V} {C P : Edges V}

theorem supportedPocket (v : verts G ⊆ X) (j : J ∈ blocks (supported G) (Cset G X))
    (u : Exterior G X J Y) (q : Q ∈ blocks G Y) : Closed (supported G) X Q := by
  have sub := (memBlocks.mp q).1.1
  refine ⟨sub.trans (u.sub.trans sdiff_subset),?_⟩
  intro a i b _ e
  obtain ⟨r,F,f,l⟩ := mem_filter.mp e.2
  have pm := exteriorFull u f
  obtain ⟨t,z,h⟩ := memV.mp (pm.2.symm.subset (mem_union_right J (sub i)))
  have eq := f.uniq (mem_filter.mp z).1 l h (mem_insert_self _ _)
  have w : b ∈ J ∪ Y := (mem_filter.mp z).2 (eq.symm ▸ (by simp : b ∈ ({a,b} : Finset V)))
  have nb : b ∉ J := fun k => (mem_sdiff.mp (u.sub (sub i))).2
    ((ordinaryClosed v j).2 _ k _ (mem_sdiff.mp (u.sub (sub i))).1 (adjSym e))
  exact (memBlocks.mp q).1.2 _ i _ ((mem_union.mp w).resolve_left nb) ⟨e.1,r⟩

theorem connectedIn (c : Connected G S) (s : S ⊆ X) (q : Closed G X Q)
    (i : ¬Disjoint S Q) : S ⊆ Q := by
  obtain ⟨x,j,k⟩ := not_disjoint_iff.mp i
  have eq := c.2 (S ∩ Q) ⟨inter_subset_left,fun _ t _ u e =>
    mem_inter.mpr ⟨u,q.2 _ (mem_inter.mp t).2 _ (s u) e⟩⟩ ⟨x,mem_inter.mpr ⟨j,k⟩⟩
  exact eq.symm.subset.trans inter_subset_right

def hitPockets (G : Edges V) (Y D : Finset V) := (blocks G Y).filter (fun Q => ¬Disjoint D Q)
def occupied (G : Edges V) (Y : Finset V) (C : Edges V) :=
  (blocks G Y).filter (fun Q => ∃ K ∈ C, ¬Disjoint K Q)
def specialPockets (G : Edges V) (J Y Z : Finset V) (C B : Edges V) :=
  hitPockets G Y Z ∪ occupied G Y (C.erase J) ∪ hitPockets G Y (verts B)

theorem hitCount (G : Edges V) (Y D : Finset V) : (hitPockets G Y D).card ≤ D.card := by
  have pick (Q) (q : Q ∈ hitPockets G Y D) : ∃ x ∈ D, x ∈ Q :=
    not_disjoint_iff.mp (mem_filter.mp q).2
  choose x i j using pick
  rw [← card_attach (s := hitPockets G Y D)]
  apply card_le_card_of_injOn (fun a => x a.val a.2) (fun a _ => i _ a.2)
  intro a _ b _ eq
  dsimp only at eq
  exact Subtype.ext (blockEqual (memBlocks.mp (mem_filter.mp a.2).1)
    (memBlocks.mp (mem_filter.mp b.2).1) (j _ a.2) (eq.symm ▸ j _ b.2))

theorem occupiedBound (v : verts G ⊆ X) (j : J ∈ blocks (supported G) (Cset G X))
    (u : Exterior G X J Y) (c : C ⊆ blocks (supported G) (Cset G X)) :
    (occupied G Y C).card ≤ C.card := by
  have pick (Q) (q : Q ∈ occupied G Y C) : ∃ K ∈ C, ¬Disjoint K Q := (mem_filter.mp q).2
  choose f b r using pick
  have cover (Q) (q : Q ∈ occupied G Y C) : f Q q ⊆ Q :=
    connectedIn (memBlocks.mp (c (b _ q))).2 (ordinaryClosed v (c (b _ q))).1
      (supportedPocket v j u (mem_filter.mp q).1) (r _ q)
  rw [← card_attach (s := occupied G Y C)]
  apply card_le_card_of_injOn (fun a => f a.val a.2) (fun a _ => b _ a.2)
  intro a _ d _ eq
  dsimp only at eq
  obtain ⟨x,t⟩ := (memBlocks.mp (c (b _ a.2))).2.1
  exact Subtype.ext (blockEqual (memBlocks.mp (mem_filter.mp a.2).1)
    (memBlocks.mp (mem_filter.mp d.2).1) (cover _ a.2 t) (cover _ d.2 (eq ▸ t)))

theorem specialBound (v : verts G ⊆ X) (j : J ∈ C)
    (c : C ⊆ blocks (supported G) (Cset G X)) (u : Exterior G X J Y)
    (n : C.card ≤ h) (z : Z.card ≤ 2) (b : Match G B) (sz : B.card ≤ 2*h) :
    (specialPockets G J Y Z C B).card ≤ 5*h+1 := by
  have o := occupiedBound v (c j) u ((erase_subset J C).trans c)
  rw [card_erase_of_mem j] at o
  have t := card_pos.mpr (show C.Nonempty from ⟨_,j⟩)
  have e := hitCount G Y (verts B)
  rw [b.count] at e
  unfold specialPockets
  refine (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans ?_)
  have := hitCount G Y Z
  omega

theorem jointBoundarySize (D : Edges V) (n : D.card ≤ h) (U : Finset V → Finset V)
    (b : ∀ J ∈ D, (boundary M (U J)).card ≤ 2) :
    (D.biUnion (fun J => boundary M (U J))).card ≤ 2*h := by
  refine card_biUnion_le.trans ((sum_le_sum b).trans ?_)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
  omega

theorem residualPocket (f : F ⊆ G) (q : Q ∈ blocks G Y) (cl : boundary F (J ∪ Y) = ∅)
    (c : Connected F S) (d : Disjoint S J) (i : ¬Disjoint S Q) : S ⊆ Q := by
  refine (connectedIn c (Subset.refl S) (Q := S ∩ Q) ?_ (by
    obtain ⟨x,a,b⟩ := not_disjoint_iff.mp i
    exact not_disjoint_iff.mpr ⟨x,a,mem_inter.mpr ⟨a,b⟩⟩)).trans inter_subset_right
  refine ⟨inter_subset_left,?_⟩
  intro x l y t e
  have a := (mem_inter.mp l).2
  have xy := (memBlocks.mp q).1.1 a
  have b : y ∈ J ∪ Y := by
    by_contra no
    exact eq_empty_iff_forall_notMem.mp cl _ (mem_filter.mpr
      ⟨e.2,(pairCross e.1).mpr (.inl ⟨mem_union_right _ xy,no⟩)⟩)
  exact mem_inter.mpr ⟨t,(memBlocks.mp q).1.2 _ a _
    ((mem_union.mp b).resolve_left (disjoint_left.mp d t)) ⟨e.1,f e.2⟩⟩

theorem isolatedOwner (f : F ⊆ G) (j : J ∈ C)
    (cl : boundary F (J ∪ Y) = ∅)
    (block : ∀ Q ∈ specialPockets G J Y Z C B, ∀ a ∈ J, ∀ b ∈ Q, ¬adj F a b)
    (c : Connected F S) (outside : ∀ K ∈ C, Disjoint S K)
    (i : a ∈ J) (t : x ∈ S) (e : adj F a x) :
    ∃ Q ∈ blocks G Y, Q ∉ specialPockets G J Y Z C B ∧ S ⊆ Q ∧
      ∀ K ∈ C, K ≠ J → Disjoint K Q := by
  have r := cl
  have p : x ∈ J ∪ Y := by
    by_contra no
    exact eq_empty_iff_forall_notMem.mp r _ (mem_filter.mpr
      ⟨e.2,(pairCross e.1).mpr (.inl ⟨mem_union_left _ i,no⟩)⟩)
  obtain ⟨Q,q,b⟩ := blockExists G ((mem_union.mp p).resolve_left (disjoint_left.mp (outside _ j) t))
  have n : Q ∉ specialPockets G J Y Z C B := fun w => block _ w _ i _ b e
  refine ⟨Q,q,n,residualPocket f q r c (outside _ j) (not_disjoint_iff.mpr ⟨x,t,b⟩),?_⟩
  intro K k d
  by_contra bad
  exact n (mem_union_left _ (mem_union_right _ (mem_filter.mpr
    ⟨q,K,mem_erase.mpr ⟨d,k⟩,bad⟩)))

end C3
