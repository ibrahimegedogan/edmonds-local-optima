module
public import Windows
public import Cutwidth
public import VectorDP

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {P Q : Finset V} {C D : Edges V} {pot : V → ℚ} {zt : Finset V → ℚ}

theorem deepGuard (g : Landscape G M F L X x y pot zt h) (u : U ∈ deepCuts L M X h) :
    Guarded G M X y x h U := by
  obtain ⟨_,s,a,b,o,c,_⟩ := deepInfo g u
  apply plainGuard ⟨s,a,b,o,c⟩
  obtain ⟨P,p,small⟩ := leftWindow (U := U) g
  obtain ⟨Q,q,large⟩ := rightWindow (U := U) g
  have w := intervalBounded g (p.imp_right And.left) (q.imp_right And.left)
    (massWindow g u small large)
  have l : P ⊆ U := p.elim (fun e => e ▸ empty_subset _) (fun r => r.2.1.1)
  have r : U ⊆ Q := q.elim (fun e => e.symm ▸ s) (fun k => k.2.1.1)
  let R := Q \ P
  obtain ⟨sm,v⟩ := allowedData G X
  have sub : boundary (Hgraph G X) U ⊆ (R ×ˢ R).image (fun z => ({z.1,z.2} : Finset V)) := by
    intro e i
    obtain ⟨z,j,t,k,ag,rfl⟩ := crossPairIn sm i
    have edge : adj G z t := ⟨ag.1,(mem_filter.mp (mem_filter.mp ag.2).1).1⟩
    have tv := v (memV.mpr ⟨_,ag.2,show t ∈ ({z,t} : Finset V) by simp⟩)
    have nz : z ∉ P := by
      rcases p with rfl|⟨m,n,big⟩
      · simp
      exact fun d => big.not_ge (deepSpan g m u n edge d (mem_sdiff.mpr ⟨tv,k⟩))
    have tq : t ∈ Q := by
      rcases q with rfl|⟨m,n,big⟩
      · exact tv
      exact by_contra fun d => big.not_ge (deepSpan g u m n edge j (mem_sdiff.mpr ⟨tv,d⟩))
    exact mem_image.mpr ⟨(z,t),mem_product.mpr
      ⟨mem_sdiff.mpr ⟨r j,nz⟩,mem_sdiff.mpr ⟨tq,fun a => k (l a)⟩⟩,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (by
    rw [card_product,pow_two]; exact Nat.mul_le_mul w w))

theorem deepChain (g : Landscape G M F L X x y pot zt h) (sub : P ⊆ Q)
    (left : P = ∅ ∨ P ∈ deepCuts L M X h) (right : Q = X ∨ Q ∈ deepCuts L M X h) :
    Chain (Guarded G M X y x h) (width h) P Q := by
  induction size : Q.card - P.card using Nat.strong_induction_on generalizing P Q with
  | ind k ih =>
    by_cases a : (between (deepCuts L M X h) P Q).Nonempty
    · obtain ⟨U,i⟩ := a
      obtain ⟨m,p,q⟩ := mem_filter.mp i
      have := card_lt_card p
      have := card_lt_card q
      exact concat (deepGuard g m)
        (ih _ (show U.card - P.card < k by omega) p.1 left (.inr m) rfl)
        (ih _ (show Q.card - U.card < k by omega) q.1 (.inr m) right rfl)
    exact jump sub (intervalBounded g left right (by
      rw [not_nonempty_iff_eq_empty.mp a,sum_empty]; positivity))

theorem positiveSupport (l : Reduced X L x) (d : Dual G X L (pmVec M) pot zt)
    (f : PM G X F) (eq : tau X L pot zt = ∑ e ∈ F, pmVec M e)
    (v : tau X L pot zt ≤ h) :
    ∃ D, Reduced X D x ∧ Dual G X D (pmVec M) pot zt ∧ tau X D pot zt ≤ h ∧
      (∀ S ∈ D, 0 < zt S ∧ (boundary F S).card = 1) := by
  let D := L.filter fun S => 0 < zt S
  have sub : D ⊆ L := filter_subset _ _
  have zero (S) (j : S ∈ L) (b : S ∉ D) : zt S = 0 :=
    le_antisymm (le_of_not_gt fun a => b (mem_filter.mpr ⟨j,a⟩)) (d.1 S j).2.2
  refine ⟨D,⟨fun _ i _ j => l.1 _ (sub i) _ (sub j),fun _ i => l.2 _ (sub i)⟩,
    ⟨fun _ i => d.1 _ (sub i),?_⟩,?_,fun _ i => ⟨(mem_filter.mp i).2,
      optimumCross d (sub i) f eq (mem_filter.mp i).2⟩⟩
  · intro e j
    have k : loadCut D zt e = loadCut L zt e :=
      sum_subset sub (fun S i n => by simp [zero S i n])
    unfold slack
    rw [k]
    exact d.2 e j
  rw [tau,sum_subset sub zero]
  exact v

theorem splitFreeGeneral (h : ℕ) (pos : 1 ≤ h) : SplitFreeCase V h := by
  intro G X x y M g v p i j n m ok ns
  by_cases big : 2*B₀ h < X.card
  case neg =>
    apply jump (empty_subset _)
    rw [sdiff_empty]
    unfold width; nlinarith
  obtain ⟨F,L,pot,zt,f,l,d,eq,b,_⟩ := C3.optimalLaminar g v p.1 i ok
  obtain ⟨D,r,t,u,one⟩ := positiveSupport l d f eq b
  have hb := highBranch p m (by simp [insert_subset_iff,i,j]) (card_pair n) pos ok ns t u
  have data : Landscape G M F D X x y pot zt h :=
    ⟨m,i,j,n,r,t,u,ns,f,fun _ s => (one _ s).2,hb,big⟩
  have chain := deepChain data (empty_subset X) (.inl rfl) (.inl rfl)
  have a := reverseChain p.1 m i j n chain
  simpa using a

theorem boundedChain (pos : 1 ≤ h) (g : Simple G) (v : verts G ⊆ X) (p : Elementary G X)
    (i : x ∈ X) (j : y ∈ X) (n : x ≠ y) (m : PM G (X \ {x,y}) M) (ok : Score G X M h) :
    Chain (BoundedShore G M X x y h) (width h) ∅ X :=
  restoreWidth (splitFreeGeneral h pos) g v p i j n m ok

theorem cutwidthGeneral (pos : 1 ≤ h) (g : Simple G) (v : verts G ⊆ X) (p : Elementary G X)
    (i : x ∈ X) (j : y ∈ X) (n : x ≠ y) (m : PM G (X \ {x,y}) M) (ok : Score G X M h) :
    HasCutwidth (Hgraph G X) X (2*D₀ h+(width h)^2) :=
  chainCutwidth (boundedChain pos g v p i j n m ok)

theorem elementaryTestGeneral (pos : 1 ≤ h) (g : Simple G) (v : verts G ⊆ X)
    (p : Elementary G X) (i : x ∈ X) (j : y ∈ X) (n : x ≠ y) (sub : H ⊆ G)
    (w : Finset V → ℕ) (k : ℕ) :
    ChainTest G H X x y h w k ↔ ∃ W, PM H (X \ {x,y}) W ∧ Score G X W h ∧ k ≤ gain w W :=
  elementaryTest (splitFreeGeneral h pos) g v p i j n sub w k

end C3
