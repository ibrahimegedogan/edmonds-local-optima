module
public import TightEnds

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {R D Q Y : Finset V} {C P : Edges V}

theorem eraseBarrier (bc : Bicritical G X) (s : S ⊆ X) (i : x ∈ S)
    (_j : y ∈ X \ S) (only : ∀ u ∈ S, adj G u y → u = x)
    (w : BarrierFamily G (X \ {x,y}) R C) (a : R ∪ verts C ⊆ S.erase x) : False := by
  have n : x ∉ R := fun r => notMem_erase _ _ (a (mem_union_left _ r))
  apply barrierCrash bc (Subset.refl _) w (w.1.trans sdiff_subset) (s i) n
  intro Q q
  have c := oddClosed (w.2.1 q)
  have sub (u) (t : u ∈ Q) := a (mem_union_right _ (memV.mpr ⟨_,q,t⟩))
  refine ⟨?_,?_⟩
  · intro u h
    have := c.1 h
    simp at this ⊢; tauto
  intro u h v k e
  apply c.2 _ h v _ e
  have d : v ≠ y := fun z => (mem_erase.mp (sub u h)).1
    (only _ (mem_erase.mp (sub u h)).2 (z ▸ e))
  simp at k ⊢
  tauto

theorem uniqueEnds (b : Brick G X) (w : properTight G X S)
    (i : x ∈ S) (j : y ∈ X \ S) (e : adj G x y)
    (c : Connected G (S.erase x)) (d : Connected G ((X \ S).erase y))
    (left : ∀ u ∈ X \ S, adj G x u → u = y)
    (right : ∀ u ∈ S, adj G u y → u = x) : False := by
  let Y := X \ {x,y}
  have s := w.1
  have p := b.2.2.2.1
  have bc := b.2.2.2.2
  have r : Connected G Y := p.2 _ (by simp [insert_subset_iff,s i,(mem_sdiff.mp j).1])
    (card_pair e.1).le
  have a : S.erase x ⊆ Y := by
    intro v h
    obtain ⟨n,l⟩ := mem_erase.mp h
    exact mem_sdiff.mpr ⟨s l,by simp [n,show v ≠ y from fun z => (mem_sdiff.mp j).2 (z ▸ l)]⟩
  have eq : Y \ S.erase x = (X \ S).erase y := by ext; simp [Y]; grind
  rw [← eq] at d
  obtain ⟨u,l⟩ := c.1
  obtain ⟨v,h⟩ := d.1
  obtain ⟨o,_,k,z,m,n,t⟩ := leavesSet r (a l) l (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  have tr (M) (r : PM G Y M) : Tracks M (S.erase x) := by
    have h := pmInsert e (s i) (mem_sdiff.mp j).1 r
    exact fun _ l => tightTrack w.2.2.2 h i (mem_sdiff.mp j).2 (mem_insert_self _ _) _
      (mem_insert_of_mem l)
  obtain ⟨R,C,p,h⟩ := shoreFamily (bc _ (s i) _ (mem_sdiff.mp j).1 e.1) a c d k
    (mem_sdiff.mpr ⟨m,n⟩) t tr
  rcases h with h|h
  · exact eraseBarrier bc s i j right p h
  rw [eq] at h
  have z : x ∈ X \ (X \ S) := by rw [Finset.sdiff_sdiff_eq_self s]; exact i
  rw [pair_comm x y] at p
  exact eraseBarrier bc sdiff_subset j z (fun u k e => left _ k (adjSym e)) p h

def cutStar (G : Edges V) (S : Finset V) (x : V) :=
  G.filter fun e => x ∉ e ∨ Disjoint e (S.erase x)

theorem starKeep {u v : V} (e : adj G u v) (n : u ≠ x) (l : v ≠ x) :
    adj (cutStar G S x) u v := ⟨e.1,mem_filter.mpr ⟨e.2,.inl (by simp [Ne.symm n,Ne.symm l])⟩⟩

theorem starAt (_i : x ∈ S) (j : y ∉ S) (e : adj G x y) : adj (cutStar G S x) x y :=
  ⟨e.1,mem_filter.mpr ⟨e.2,.inr (by simp [j])⟩⟩

theorem starConnected (_i : x ∈ S) (c : Connected G (S.erase x)) :
    Connected (cutStar G S x) (S.erase x) := by
  refine ⟨c.1,fun T t h => c.2 T ⟨t.1,?_⟩ h⟩
  intro u l v r e
  exact t.2 _ l _ r (starKeep e (mem_erase.mp (t.1 l)).1 (mem_erase.mp r).1)

theorem starOther (s : S ⊆ X) (i : x ∈ S) (j : y ∈ X \ S) (e : adj G x y)
    (c : Connected G (X \ S)) : Connected (cutStar G S x) (X \ S.erase x) := by
  have eq : X \ S.erase x = insert x (X \ S) := by ext; simp; grind
  rw [eq]
  have n (v) (r : v ∈ X \ S) : v ≠ x := fun l => (mem_sdiff.mp r).2 (l.symm ▸ i)
  have a := starAt i (mem_sdiff.mp j).2 e
  refine ⟨⟨_,mem_insert_self _ _⟩,?_⟩
  intro T t h
  have m : (T ∩ (X \ S)).Nonempty := by
    obtain ⟨u,k⟩ := h
    rcases mem_insert.mp (t.1 k) with rfl|z
    · exact ⟨_,mem_inter.mpr ⟨t.2 _ k _ (mem_insert_of_mem j) a,j⟩⟩
    exact ⟨_,mem_inter.mpr ⟨k,z⟩⟩
  have b : T ∩ (X \ S) = X \ S := c.2 _ ⟨inter_subset_right,fun _ k _ l e =>
    mem_inter.mpr ⟨t.2 _ (mem_inter.mp k).1 _ (mem_insert_of_mem l)
      (starKeep e (n _ (mem_inter.mp k).2) (n _ l)),l⟩⟩ m
  have r := b.symm.subset.trans inter_subset_left
  exact Subset.antisymm t.1 (insert_subset (t.2 _ (r j) _ (mem_insert_self _ _) (adjSym a)) r)

end C3
