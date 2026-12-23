module
public import ShoreFamily

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {R D Q Y : Finset V} {C P : Edges V}

theorem brickOdd (bc : Bicritical G X) (r : R ⊆ X) (sz : 2 ≤ R.card) :
    (oddBlocks G (X \ R)).card + 2 ≤ R.card := by
  obtain ⟨T,t,k⟩ := exists_subset_card_eq sz
  obtain ⟨u,v,n,rfl⟩ := card_eq_two.mp k
  have i := r (t (mem_insert_self _ _))
  have j : v ∈ X := r (t (by simp))
  have p := bc _ i _ j n
  have h := oddBudget p (sdiff_subset_sdiff r (Subset.refl {u,v}))
  rw [show (X \ {u,v}) \ (R \ {u,v}) = X \ R by ext; simp; grind,
    card_sdiff_of_subset t,card_pair n] at h
  omega

theorem blockRestrict {H : Edges V} (sub : H ⊆ G) (q : Q ∈ oddBlocks H S)
    (w : Closed G T Q) : Q ∈ oddBlocks G T := by
  obtain ⟨a,b⟩ := mem_filter.mp q
  have c := (memBlocks.mp a).2
  exact mem_filter.mpr ⟨memBlocks.mpr ⟨w,c.1,fun U t i => c.2 U ⟨t.1,fun u l v r e =>
    t.2 u l v r ⟨e.1,sub e.2⟩⟩ i⟩,b⟩

theorem barrierCrash (bc : Bicritical G X) (sub : H ⊆ G) (w : BarrierFamily H Y R C)
    (r : R ⊆ X) (xv : x ∈ X) (n : x ∉ R)
    (cl : ∀ Q ∈ C, Closed G (X \ insert x R) Q) : False := by
  have z := card_pos.mpr w.2.2.2.2
  have sz := card_insert_of_notMem n
  have h := brickOdd bc (insert_subset xv r) (by omega)
  have b := card_le_card (show C ⊆ oddBlocks G (X \ insert x R) from fun Q q =>
    blockRestrict sub (w.2.1 q) (cl Q q))
  rw [w.2.2.1] at b
  omega

theorem noRowStar (bc : Bicritical G X) (p : ThreeConnected G X)
    (sub : H ⊆ G) (w : BarrierFamily H X R C) (xv : x ∈ X)
    (a : ∃ y z, y ≠ z ∧ adj H x y ∧ adj H x z) (v : verts H ⊆ X)
    (outside : ∃ z ∈ X, z ∉ insert x (R ∪ verts C))
    (cl : ∀ Q ∈ C, x ∉ Q → Closed G (X \ R) Q)
    (cut : ∀ Q ∈ C, ∀ z ∈ Q, z ≠ x → ∀ y ∈ X \ insert x R, adj G z y → y ∈ Q) : False := by
  obtain ⟨z,k,b⟩ := outside
  have h (Q) (q : Q ∈ C) (n : x ∉ Q) := blockRestrict sub (w.2.1 q) (cl Q q n)
  by_cases m : x ∈ verts C
  · obtain ⟨Q,q,i⟩ := memV.mp m
    have d : C.erase Q ⊆ oddBlocks G (X \ R) := by
      intro T t
      obtain ⟨n,s⟩ := mem_erase.mp t
      exact h _ s (fun l => n (blockEqual (memBlocks.mp (mem_filter.mp (w.2.1 s)).1)
        (memBlocks.mp (mem_filter.mp (w.2.1 q)).1) l i))
    by_cases big : 2 ≤ R.card
    · have := brickOdd bc w.1 big
      have t := card_le_card d
      rw [card_erase_of_mem q,w.2.2.1] at t
      omega
    have zt : z ∈ X \ insert x R := mem_sdiff.mpr ⟨k,fun l => b ((insert_subset_insert x
      subset_union_left) l)⟩
    have small : (insert x R).card ≤ 2 := (card_insert_le _ _).trans (by omega)
    have c := p.2 _ (insert_subset xv w.1) small
    have eq : Q.erase x = X \ insert x R := by
      refine c.2 _ ⟨?_,?_⟩ ?_
      · intro y l
        obtain ⟨n,r⟩ := mem_erase.mp l
        have := (oddClosed (w.2.1 q)).1 r
        simp at this ⊢; tauto
      · intro u l y r e
        exact mem_erase.mpr ⟨fun t => (mem_sdiff.mp r).2 (mem_insert.mpr (.inl t)),
          cut _ q _ (mem_erase.mp l).2 (mem_erase.mp l).1 _ r e⟩
      obtain ⟨u,y,n,l,r⟩ := a
      have inQ (y) (e : adj H x y) (b : y ∉ R) : y ∈ Q.erase x :=
        mem_erase.mpr ⟨Ne.symm e.1,(oddClosed (w.2.1 q)).2 _ i _
          (mem_sdiff.mpr ⟨v (memV.mpr ⟨_,e.2,by simp⟩),b⟩) e⟩
      by_cases uR : u ∈ R
      · exact ⟨_,inQ y r (fun yR => n (card_le_one.mp (by omega : R.card ≤ 1) _ uR _ yR))⟩
      exact ⟨_,inQ u l uR⟩
    exact b (mem_insert_of_mem (mem_union_right _ (memV.mpr ⟨_,q,(mem_erase.mp (eq.symm.subset zt)).2⟩)))
  have l : C ⊆ oddBlocks G (X \ R) := fun _ q => h _ q (fun i => m (memV.mpr ⟨_,q,i⟩))
  have n : z ∉ R := fun t => b (mem_insert_of_mem (mem_union_left _ t))
  apply barrierCrash (x := z) bc sub w w.1 k n
  intro Q q
  have r := oddClosed (l q)
  refine ⟨?_,fun u i y j e => r.2 _ i _ ((sdiff_subset_sdiff (Subset.refl X) (subset_insert z R)) j) e⟩
  intro y i
  have t := r.1 i
  have d : y ≠ z := fun l => b (mem_insert_of_mem (mem_union_right _ (memV.mpr ⟨_,q,l ▸ i⟩)))
  simp at t ⊢
  tauto

end C3
