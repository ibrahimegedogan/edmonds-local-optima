module
public import TightShores

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {R D Q Y : Finset V} {C P : Edges V}

theorem leafEnd (p : ThreeConnected G X) (s : S ⊆ X) (c : Connected G S)
    (big : 3 ≤ S.card) (out : (X \ S).Nonempty) :
    ∃ x ∈ S, Connected G (S.erase x) ∧ ∃ y ∈ X \ S, adj G x y := by
  let L := S.powerset.filter fun D =>
    ∃ x ∈ S, D ∈ blocks G (S.erase x) ∧ ∃ y ∈ X \ S, adj G x y
  have f : L.Nonempty := by
    obtain ⟨x,i⟩ := c.1
    obtain ⟨y,j⟩ := out
    obtain ⟨u,_,l,v,a,b,e⟩ := leavesSet (fullConnect p) (s i) i (mem_sdiff.mp j).1 (mem_sdiff.mp j).2
    obtain ⟨z,h⟩ := card_pos.mp (by rw [card_erase_of_mem l]; omega : 0 < (S.erase u).card)
    obtain ⟨D,d,_⟩ := blockExists G h
    exact ⟨D,mem_filter.mpr ⟨mem_powerset.mpr ((memBlocks.mp d).1.1.trans (erase_subset _ _)),
      _,l,d,_,mem_sdiff.mpr ⟨a,b⟩,e⟩⟩
  obtain ⟨D,i,top⟩ := exists_max_image L Finset.card f
  obtain ⟨a,x,l,d,y,t,e⟩ := mem_filter.mp i
  obtain ⟨h,m⟩ := memBlocks.mp d
  refine ⟨x,l,?_,_,t,e⟩
  suffices eq : D = S.erase x by rwa [← eq]
  apply Subset.antisymm h.1
  intro z b
  by_contra bad
  obtain ⟨E,q,k⟩ := blockExists G b
  have sep : Disjoint D E := disjoint_left.mpr fun _ i j =>
    bad ((blockEqual (memBlocks.mp d) (memBlocks.mp q) i j).symm ▸ k)
  have cx : Connected G (X.erase x) := by
    have r := p.2 {x} (singleton_subset_iff.mpr (s l)) (by simp)
    rwa [sdiff_singleton_eq_erase] at r
  have es := (memBlocks.mp q).1
  obtain ⟨u,_,r,v,a1,n,edge⟩ := leavesSet cx
    (mem_erase.mpr ⟨(mem_erase.mp b).1,s (mem_erase.mp b).2⟩) k
    (mem_erase.mpr ⟨fun (g : y = x) => (mem_sdiff.mp t).2 (g.symm ▸ l),(mem_sdiff.mp t).1⟩)
    (fun l => (mem_sdiff.mp t).2 (mem_erase.mp (es.1 l)).2)
  have vS : v ∉ S := fun j => n (es.2 _ r _ (mem_erase.mpr ⟨(mem_erase.mp a1).1,j⟩) edge)
  obtain ⟨ne,uS⟩ := mem_erase.mp (es.1 r)
  obtain ⟨T,w,tx⟩ := blockExists G (mem_erase.mpr ⟨Ne.symm ne,l⟩)
  have dt : D ⊆ S.erase u := fun _ j => mem_erase.mpr
    ⟨fun g => disjoint_left.mp sep j (g.symm ▸ r),mem_powerset.mp a j⟩
  have nx : x ∉ D := fun j => notMem_erase _ _ (h.1 j)
  obtain ⟨o,oo⟩ := m.1
  obtain ⟨b1,_,dd,b2,bs,no,ee⟩ := leavesSet c (mem_powerset.mp a oo) oo l nx
  have eq : b2 = x := by
    by_contra u
    exact no (h.2 _ dd _ (mem_erase.mpr ⟨u,bs⟩) ee)
  subst b2
  have cc := (memBlocks.mp w).1
  have zt := cc.2 _ tx _ (dt dd) (adjSym ee)
  have inc := connectedIn m dt cc (not_disjoint_iff.mpr ⟨_,dd,zt⟩)
  exact (top T (mem_filter.mpr ⟨mem_powerset.mpr (cc.1.trans (erase_subset _ _)),_,uS,w,_,
    mem_sdiff.mpr ⟨(mem_erase.mp a1).2,vS⟩,edge⟩)).not_gt
    (card_lt_card ⟨inc,fun j => nx (j tx)⟩)

def properTight (G : Edges V) (X S : Finset V) :=
  S ⊆ X ∧ 3 ≤ S.card ∧ 3 ≤ (X \ S).card ∧ Tight G X S

theorem goodEnds (b : Brick G X) (a : properTight G X U) :
    ∃ S, properTight G X S ∧ ∃ x ∈ S, ∃ y ∈ X \ S,
      adj G x y ∧ Connected G (S.erase x) ∧ Connected G ((X \ S).erase y) := by
  let L := X.powerset.filter (properTight G X)
  obtain ⟨S,i,minimal⟩ := exists_min_image L Finset.card
    (show L.Nonempty from ⟨_,mem_filter.mpr ⟨mem_powerset.mpr a.1,a⟩⟩)
  have w := (mem_filter.mp i).2
  obtain ⟨s,l,r,t⟩ := w
  have p := b.2.2.2.1
  have bc := b.2.2.2.2
  have out : (X \ (X \ S)).Nonempty := by rw [Finset.sdiff_sdiff_eq_self s]; exact card_pos.mp (by omega)
  have c := tightConnected bc (fullConnect p) sdiff_subset (card_pos.mp (by omega : 0 < (X \ S).card))
    out (tightSwap t)
  obtain ⟨y,j,d,x,k,e⟩ := leafEnd p sdiff_subset c r out
  rw [Finset.sdiff_sdiff_eq_self s] at k
  refine ⟨S,⟨s,l,r,t⟩,x,k,y,j,adjSym e,?_,d⟩
  obtain ⟨M,m,h⟩ := brickPair bc (s k) (mem_sdiff.mp j).1 (adjSym e)
  have tr := tightTrack t m k (mem_sdiff.mp j).2 h
  have pm := tracksPM m.1 tr ((erase_subset _ _).trans (s.trans m.2.symm.subset))
  obtain ⟨z,v⟩ := card_pos.mp (by rw [card_erase_of_mem k]; omega : 0 < (S.erase x).card)
  obtain ⟨Q,q,_⟩ := blockExists G v
  obtain ⟨f,g⟩ := memBlocks.mp q
  have ev := pmEven (pmClosed pm f)
  have big := card_pos.mpr g.1
  have n : x ∉ Q := fun a => notMem_erase _ _ (f.1 a)
  have sub := insert_subset k (f.1.trans (erase_subset _ _))
  have eq := card_insert_of_notMem n
  have bound := minimal (insert x Q) (mem_filter.mpr ⟨mem_powerset.mpr (sub.trans s),
    sub.trans s,by omega,r.trans (card_le_card (sdiff_subset_sdiff (Subset.refl _) sub)),
    smallTight s t k q ev⟩)
  have same := eq_of_subset_of_card_le f.1 (by rw [card_erase_of_mem k]; omega)
  rwa [← same]

end C3
