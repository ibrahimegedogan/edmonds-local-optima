module
public import DualTree

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {w zt : Finset V → ℚ} {pot : V → ℚ} {r : ℚ}
  {s t : Finset V → ℚ}

def Avoids (G L : Edges V) (zt : Finset V → ℚ) (U : Finset V) (t : Finset V → ℚ) :=
  ∀ x ∈ U, ∀ y ∈ U, adj G x y → ¬Routes L zt x y t

def HighBranch (G L : Edges V) (X : Finset V) (pot : V → ℚ) (zt : Finset V → ℚ) (h : ℕ) :=
  ∀ t, ¬IsLow L pot zt h X t → ∃ U ⊆ X, Connected G U ∧
    (X \ U).card < B₀ h ∧ Avoids G L zt U t

theorem highBranch (p : Elementary G X) (m : PM G (X \ Z) M) (z : Z ⊆ X)
    (sz : Z.card = 2) (pos : 1 ≤ h) (ok : Score G X M h) (ns : ∀ S, ¬Split G M X S)
    (d : Dual G X L w pot zt) (val : tau X L pot zt ≤ h) :
    HighBranch G L X pot zt h := by
  intro t high
  unfold IsLow at high
  push Not at high
  obtain ⟨a,i,v⟩ := high
  obtain ⟨U,u,b⟩ := outsideBound p i rfl m z sz pos ok ns
  have sub := (memBlocks.mp u).1.1
  have neg (y) (j : y ∈ U) : adjusted L pot zt y t < 0 := by
    obtain ⟨l,r⟩ := mem_sdiff.mp (sub j)
    obtain ⟨ne,f⟩ := deletableOutside p i l r
    linarith [adjustedDeletion d val i l ne f t]
  refine ⟨U,sub.trans sdiff_subset,(memBlocks.mp u).2,b,?_⟩
  intro x l y r e path
  linarith [neg x l,neg y r,adjustedEdge d e path,(d.2 _ e.2).1]

theorem avoidsSide (l : Laminar L) (q : S ∈ L) (v : 0 ≤ r) (b : r ≤ zt S)
    (c : Connected G U) (h : Avoids G L zt U (along zt S r)) (i : x ∈ U) (j : x ∈ S) :
    U ⊆ S := by
  have eq : U ∩ S = U := c.2 _ ⟨inter_subset_left,fun a k y m e =>
    mem_inter.mpr ⟨m,by_contra (fun no => h a (mem_inter.mp k).1 y m e
      (crossRoutes l q (mem_inter.mp k).2 no v b))⟩⟩ ⟨_,mem_inter.mpr ⟨i,j⟩⟩
  exact eq.symm.subset.trans inter_subset_right

theorem deepLow (l : Laminar L) (d : Dual G X L w pot zt) (hB : HighBranch G L X pot zt h)
    (q : S ∈ L) (a : B₀ h ≤ S.card) (b : B₀ h ≤ (X \ S).card) (v : 0 ≤ r) (k : r ≤ zt S) :
    IsLow L pot zt h X (along zt S r) := by
  by_contra n
  obtain ⟨U,_,c,t,o⟩ := hB _ n
  have ex : ¬ S ⊆ X \ U := fun s => by have := card_le_card s; omega
  obtain ⟨x,i,j⟩ := not_subset.mp ex
  have u : x ∈ U := by_contra (fun z => j (mem_sdiff.mpr ⟨(d.1 _ q).1 i,z⟩))
  have := card_le_card (sdiff_subset_sdiff (Subset.refl X) (avoidsSide l q v k c o u i))
  omega

theorem midpointLow (l : Laminar L) (d : Dual G X L w pot zt) (hB : HighBranch G L X pot zt h)
    (q : S ∈ L) (a : B₀ h < S.card) (b : B₀ h < (X \ S).card) :
    IsLow L pot zt h X (along zt S (zt S / 2)) :=
  deepLow l d hB q a.le b.le (by linarith [(d.1 S q).2.2]) (by linarith [(d.1 S q).2.2])

theorem avoidsCongr (a : Avoids G L zt U s) (eq : ∀ S ∈ L, s S = t S) :
    Avoids G L zt U t := by
  have v (x) : dz L (label zt x) s = dz L (label zt x) t :=
    sum_congr rfl fun S i => by rw [eq S i]
  intro x i y j e b
  apply a x i y j e
  rw [Routes,v x,v y]
  exact b

theorem avoidedNode (l : Reduced X L a) (d : Dual G X L w pot zt)
    (c : Connected G U) (big : 2 ≤ U.card) (q : S ∈ nodesOf X L)
    (av : Avoids G L zt U (nodePoint zt S)) (i : x ∈ U) (j : x ∈ S) :
    ∃ T ∈ L, T ⊂ S ∧ U ⊆ T := by
  let C := L.filter fun T => T ⊂ S ∧ x ∈ T
  have ne : C.Nonempty := by
    by_contra no
    have eq (T) (p : T ∈ L) : nodePoint zt S T = label zt x T := by
      have h : x ∈ T ↔ S ⊆ T := by
        refine ⟨fun k => ?_,fun u => u j⟩
        by_contra b
        have u := (comparableAt l d q (mem_insert_of_mem p) j k).resolve_left b
        exact no ⟨T,mem_filter.mpr ⟨p,⟨u,b⟩,k⟩⟩
      simp [nodePoint,label,h]
    obtain ⟨y,k,e⟩ := differentNeighbor c big i
    apply avoidsCongr av eq x i y k e
    rw [Routes,dzSelf,zero_add,dzSym]
  obtain ⟨T,p,b⟩ := exists_max_image C card ne
  obtain ⟨v,t,u⟩ := mem_filter.mp p
  have par : Parent X L T S := by
    refine ⟨t,q,?_⟩
    intro D m r
    by_contra n
    have sub := (comparableAt l d q m j (r.1 u)).resolve_left n
    have z : D ∈ L := by
      rcases mem_insert.mp m with e|w
      · subst D
        rcases mem_insert.mp q with e|w
        · exact (n e.subset).elim
        exact (n (d.1 _ w).1).elim
      exact w
    exact (card_lt_card r).not_ge (b D (mem_filter.mpr ⟨z,⟨sub,n⟩,r.1 u⟩))
  exact ⟨T,v,t,avoidsSide l.1 v le_rfl (d.1 T v).2.2 c
    (avoidsCongr av (fun _ m => (parentPoint par m).symm)) i u⟩

def CoreNode (L : Edges V) (X S : Finset V) (k : ℕ) :=
  k ≤ S.card ∧ ∀ T ∈ L, T ⊂ S → k ≤ (X \ T).card

theorem coreLow (l : Reduced X L a) (d : Dual G X L w pot zt) (hB : HighBranch G L X pot zt h)
    (big : 2*B₀ h < X.card) (q : S ∈ nodesOf X L) (core : CoreNode L X S (B₀ h)) :
    IsLow L pot zt h X (nodePoint zt S) := by
  by_contra n
  obtain ⟨U,sub,c,t,o⟩ := hB _ n
  have sx : S ⊆ X := (mem_insert.mp q).elim (fun e => e.subset) (fun v => (d.1 S v).1)
  have ex : ¬ S ⊆ X \ U := fun s => (core.1.trans (card_le_card s)).not_gt t
  obtain ⟨x,i,j⟩ := not_subset.mp ex
  have u : x ∈ U := by_contra (fun z => j (mem_sdiff.mpr ⟨sx i,z⟩))
  have b : 2 ≤ U.card := by rw [card_sdiff_of_subset sub] at t; omega
  obtain ⟨T,v,r,h⟩ := avoidedNode l d c b q o u i
  exact ((core.2 _ v r).trans (card_le_card (sdiff_subset_sdiff (Subset.refl X) h))).not_gt t

theorem centroidLow (l : Reduced X L a) (d : Dual G X L w pot zt) (hB : HighBranch G L X pot zt h)
    (big : 2*B₀ h < X.card) :
    ∃ S ∈ nodesOf X L, X.card < 2*S.card ∧ (∀ T ∈ L, T ⊂ S → 2*T.card ≤ X.card) ∧
      IsLow L pot zt h X (nodePoint zt S) := by
  obtain ⟨S,q,v⟩ := exists_min_image ((nodesOf X L).filter fun T => X.card < 2*T.card) card
    ⟨X,mem_filter.mpr ⟨mem_insert_self _ _,by omega⟩⟩
  obtain ⟨p,w⟩ := mem_filter.mp q
  have b (T) (t : T ∈ L) (r : T ⊂ S) : 2*T.card ≤ X.card :=
    le_of_not_gt fun e => (card_lt_card r).not_ge (v T (mem_filter.mpr ⟨mem_insert_of_mem t,e⟩))
  refine ⟨S,p,w,b,coreLow l d hB big p ⟨by omega,?_⟩⟩
  intro T t r
  rw [card_sdiff_of_subset (d.1 T t).1]
  have := b T t r
  omega

end C3
