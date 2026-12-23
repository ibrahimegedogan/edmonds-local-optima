module
public import StarShore

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {R D Q Y : Finset V} {C P : Edges V}

theorem starBad (b : Brick G X) (w : properTight G X S)
    (i : x ∈ S) (j : y ∈ X \ S) (e : adj G x y)
    (c : Connected G (S.erase x)) (k : z ∈ X \ S) (n : y ≠ z) (f : adj G x z) : False := by
  let H := cutStar G S x
  have sub : H ⊆ G := filter_subset _ _
  obtain ⟨s,_,r,t⟩ := w
  have p := b.2.2.2.1
  have bc := b.2.2.2.2
  have d := tightConnected bc (fullConnect p) sdiff_subset
    (show (X \ S).Nonempty from ⟨_,j⟩) (show (X \ (X \ S)).Nonempty from
      ⟨x,by rw [Finset.sdiff_sdiff_eq_self s]; exact i⟩) (tightSwap t)
  have adjY := starAt i (mem_sdiff.mp j).2 e
  have adjZ := starAt i (mem_sdiff.mp k).2 f
  have pm : HasPM H X := by
    obtain ⟨M,m⟩ := bc _ (s i) _ (mem_sdiff.mp j).1 e.1
    have a : PM H (X \ {x,y}) M :=
      ⟨⟨fun u h => mem_filter.mpr ⟨m.1.sub h,.inl (fun a =>
        (mem_sdiff.mp (m.2.subset (memV.mpr ⟨_,h,a⟩))).2 (mem_insert_self _ _))⟩,
        m.1.two,m.1.uniq⟩,m.2⟩
    exact ⟨_,pmInsert adjY (s i) (mem_sdiff.mp j).1 a⟩
  have tr (M) (m : PM H X M) : Tracks M (S.erase x) := by
    obtain ⟨v,h⟩ := mateExists m.1 (m.2.symm.subset (s i))
    have a := (mem_filter.mp (m.1.sub h)).2.resolve_left (fun g => g (mem_insert_self _ _))
    have vS : v ∉ S := fun l => disjoint_left.mp a (by simp : v ∈ ({x,v} : Finset V))
      (mem_erase.mpr ⟨Ne.symm (pairDistinct m.1 h),l⟩)
    exact tightTrack t ⟨m.1.mono sub,m.2⟩ i vS h
  have con : Connected G (X.erase x) := by
    have l := p.2 {x} (singleton_subset_iff.mpr (s i)) (by simp)
    rwa [sdiff_singleton_eq_erase] at l
  obtain ⟨u,a⟩ := c.1
  have inc := (erase_subset x S).trans s
  obtain ⟨o,_,l,v,h,g,edge⟩ := leavesSet con
    (mem_erase.mpr ⟨(mem_erase.mp a).1,inc a⟩) a
    (mem_erase.mpr ⟨Ne.symm e.1,(mem_sdiff.mp j).1⟩)
    (fun l => (mem_sdiff.mp j).2 (mem_erase.mp l).2)
  obtain ⟨R,C,B,side⟩ := shoreFamily pm inc (starConnected i c) (starOther s i j e d)
    l (mem_sdiff.mpr ⟨(mem_erase.mp h).2,g⟩)
    (starKeep edge (mem_erase.mp l).1 (mem_erase.mp h).1) tr
  have cut (Q) (q : Q ∈ C) (v) (a : v ∈ Q) (n : v ≠ x) (u) (l : u ∈ X \ insert x R)
      (e : adj G v u) : u ∈ Q := by
    have z := mem_sdiff.mp l
    simp only [mem_insert,not_or] at z
    exact (oddClosed (B.2.1 q)).2 _ a _ (mem_sdiff.mpr ⟨z.1,z.2.2⟩) (starKeep e n z.2.1)
  rcases side with side|side
  · have miss : x ∉ R ∪ verts C := fun a => notMem_erase _ _ (side a)
    apply barrierCrash bc sub B B.1 (s i) (fun t => miss (mem_union_left _ t))
    intro Q q
    have a := oddClosed (B.2.1 q)
    have nx (v) (r : v ∈ Q) := (mem_erase.mp (side (mem_union_right _ (memV.mpr ⟨_,q,r⟩)))).1
    refine ⟨?_,fun v r => cut Q q v r (nx _ r)⟩
    intro v r
    have z := a.1 r
    have := nx v r
    simp at z ⊢
    tauto
  apply noRowStar bc p sub B (s i) ⟨_,_,n,adjY,adjZ⟩ ((vmono sub).trans b.2.1)
    ⟨u,inc a,fun t => (mem_insert.mp t).elim (mem_erase.mp a).1
      (fun b => (mem_sdiff.mp (side b)).2 a)⟩ _ cut
  intro Q q nx
  have a := oddClosed (B.2.1 q)
  refine ⟨a.1,?_⟩
  intro r h v t e
  have no : r ∉ S.erase x := (mem_sdiff.mp (side (mem_union_right _ (memV.mpr ⟨_,q,h⟩)))).2
  apply a.2 _ h _ t
  by_cases vv : v = x
  · subst v
    exact ⟨e.1,mem_filter.mpr ⟨e.2,.inr (by simp [no])⟩⟩
  exact starKeep e (fun z => nx (z ▸ h)) vv

theorem brickNoTight (b : Brick G X) (S : Finset V) : ¬properTight G X S := by
  intro h
  obtain ⟨T,w,x,i,y,j,e,c,d⟩ := goodEnds b h
  apply uniqueEnds b w i j e c d
  · intro z k f
    exact by_contra fun n => starBad b w i j e c k (Ne.symm n) f
  intro z k f
  have eq := Finset.sdiff_sdiff_eq_self w.1
  have q : properTight G X (X \ T) :=
    ⟨sdiff_subset,w.2.2.1,by rw [eq]; exact w.2.1,tightSwap w.2.2.2⟩
  exact by_contra fun n => starBad b q j (eq.symm ▸ i) (adjSym e) d (eq.symm ▸ k)
    (Ne.symm n) (adjSym f)

theorem brickNoSplit (b : Brick G X) (M : Edges V) (S : Finset V) : ¬Split G M X S :=
  fun t => brickNoTight b S ⟨t.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1⟩

end C3
