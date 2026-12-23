module
public import VectorBounds

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

variable {v : Edges V → ℕ} {w : Finset V → ℕ} {D : List (Finset V)}

def advance (G : Edges V) (X S T : Finset V) (v : Edges V → ℕ) (B J : Edges V) :=
  (conditional G X T J).sup (fun F => v (boundary F S) + (F ∩ B).card)

theorem advanceExact (s : S ⊆ X) (t : S ⊆ T) (a : verts A ⊆ S) (out : ∀ e ∈ B, ¬e ⊆ S) :
    advance G X S T (vector G X S A) B = vector G X T (A ∪ B) := by
  have sub (e) (i : e ∈ A) : e ⊆ S := fun _ j => a (memV.mpr ⟨_,i,j⟩)
  have add (N : Edges V) : (N ∩ (A ∪ B)).card = (N ∩ A).card + (N ∩ B).card := by
    rw [inter_union_distrib_left,card_union_of_disjoint]
    exact disjoint_left.mpr fun e i j => out e (mem_inter.mp j).2 (sub _ (mem_inter.mp i).2)
  funext J
  apply le_antisymm
  · apply Finset.sup_le
    intro F u
    obtain ⟨i,rfl⟩ := mem_filter.mp u
    have p := memCompletions.mp i
    obtain ⟨M,q,r,b⟩ := conditionalBest p A S
    have z := leVec (exactSplice p q s r) (A ∪ B) T
    have left : exchange F M S ∩ A = M ∩ A := by
      ext e; by_cases t : e ∈ A
      · simp only [mem_inter,exchangeIn (sub _ t)]
      simp [t]
    have right : exchange F M S ∩ B = F ∩ B := by
      ext e; by_cases t : e ∈ B
      · simp only [mem_inter,exchangeOut (out _ t)]
      simp [t]
    rw [exchangeOuter p q s t r,add,left,right] at z
    exact (Nat.add_le_add_right b _).trans z
  apply Finset.sup_le
  intro F i
  rw [add]
  exact (Nat.add_le_add_right (leVec (memCompletions.mp (mem_filter.mp i).1) A S) _).trans
    (Finset.le_sup (f := fun N => vector G X S A (boundary N S) + (N ∩ B).card) i)

def Next (G : Edges V) (X : Finset V) (x y : V) (h : ℕ) (S T : Finset V) :=
  S ⊂ T ∧ T ⊆ X ∧ (T \ S).card ≤ width h ∧ (S = ∅ ∨
    (x ∈ S ∧ y ∉ S ∧ S.card % 2 = 1 ∧ (boundary (Hgraph G X) S).card ≤ D₀ h))

def Prefix (G H : Edges V) (X : Finset V) (x y : V) (h : ℕ) :
    List (Finset V) → Finset V → Edges V → Prop
  | [], T, W => T = ∅ ∧ W = ∅
  | S :: D, T, W => Next G X x y h S T ∧ ∃ A B, Prefix G H X x y h D S A ∧
      PM H ((T \ S) \ {x,y}) B ∧ W = A ∪ B

def DP (G H : Edges V) (X : Finset V) (x y : V) (h : ℕ) (w : Finset V → ℕ) :
    List (Finset V) → Finset V → (Edges V → ℕ) → ℕ → Prop
  | [], T, v, n => T = ∅ ∧ v = (fun _ => 0) ∧ n = 0
  | S :: D, T, v, n => Next G X x y h S T ∧ ∃ u k B,
      DP G H X x y h w D S u k ∧ PM H ((T \ S) \ {x,y}) B ∧
      v = advance G X S T u B ∧ (∀ J, v J ≤ h) ∧ n ≤ k + gain w B

theorem prefixPM (p : Prefix G H X x y h D T W) : PM H (T \ {x,y}) W := by
  induction D generalizing T W with
  | nil =>
    rw [Prefix] at p
    rw [p.1,p.2]
    exact ⟨blank _,by simp [verts]⟩
  | cons S D ih =>
    rw [Prefix] at p
    obtain ⟨l,A,B,a,b,rfl⟩ := p
    have sub := l.1.1
    have m := ih a
    have all := joinPM m b (disjoint_sdiff.mono sdiff_subset sdiff_subset)
    have eq : (S \ {x,y}) ∪ ((T \ S) \ {x,y}) = T \ {x,y} := by ext; simp; grind
    rwa [eq] at all

theorem prefixStep (l : Next G X x y h S T) (a : Prefix G H X x y h D S A)
    (b : PM H ((T \ S) \ {x,y}) B) :
    advance G X S T (vector G X S A) B = vector G X T (A ∪ B) ∧
    gain w (A ∪ B) = gain w A + gain w B := by
  have p := prefixPM a
  have u := p.2.subset.trans sdiff_subset
  have dis : Disjoint (verts B) S := by rw [b.2]; exact sdiff_disjoint.mono_left sdiff_subset
  exact ⟨advanceExact (l.1.1.trans l.2.1) l.1.1 u (localOutside b.1 dis),
    sum_union (disjointEdges p.1 (dis.symm.mono_left u))⟩

theorem vectorEmpty (G : Edges V) (X S : Finset V) :
    vector G X S ∅ = fun _ => 0 := by
  funext J
  exact Nat.eq_zero_of_le_zero (Finset.sup_le (fun _ _ => by simp))

theorem dpExact (G H : Edges V) (X : Finset V) (x y : V) (h : ℕ) (w : Finset V → ℕ)
    (D : List (Finset V)) (T : Finset V) (v : Edges V → ℕ) (n : ℕ) :
    DP G H X x y h w D T v n ↔ ∃ W, Prefix G H X x y h D T W ∧ Score G X W h ∧
      v = vector G X T W ∧ n ≤ gain w W := by
  induction D generalizing T v n with
  | nil => simp [DP,Prefix,Score,vectorEmpty,gain]
  | cons S D ih =>
    rw [DP]
    constructor
    · rintro ⟨l,u,k,B,d,b,rfl,cap,r⟩
      obtain ⟨A,a,_,rfl,c⟩ := (ih _ _ _).mp d
      obtain ⟨eq,pay⟩ := prefixStep (w := w) l a b
      rw [eq] at cap
      exact ⟨A ∪ B,by rw [Prefix]; exact ⟨l,A,B,a,b,rfl⟩,
        (scoreVector (S := T)).mpr cap,eq,by omega⟩
    rintro ⟨W,p,ok,rfl,r⟩
    rw [Prefix] at p
    obtain ⟨l,A,B,a,b,rfl⟩ := p
    have low : Score G X A h := fun F f =>
      (card_le_card (inter_subset_inter (Subset.refl _) subset_union_left)).trans (ok F f)
    obtain ⟨eq,pay⟩ := prefixStep (w := w) l a b
    exact ⟨l,_,gain w A,B,(ih _ _ _).mpr ⟨A,a,low,rfl,le_rfl⟩,b,eq.symm,vecLe ok T,by omega⟩

theorem chainPrefix (m : PM H (X \ {x,y}) W)
    (c : Chain (BoundedShore G W X x y h) (width h) ∅ X) :
    ∃ D, Prefix G H X x y h D X W := by
  let visit (T : Finset V) := ∃ D, Prefix G H X x y h D T (inside W T)
  have step (S T : Finset V) (sub : S ⊆ T) (b : (T \ S).card ≤ width h)
      (q : S = ∅ ∨ BoundedShore G W X x y h S) (t : T ⊆ X)
      (cl : boundary W T = ∅) (a : visit S) : visit T := by
    by_cases eq : S = T
    · exact eq ▸ a
    obtain ⟨D,d⟩ := a
    have l : Next G X x y h S T :=
      ⟨Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩,t,b,q.imp_right fun u =>
        ⟨u.1.2.1,u.1.2.2.1,u.1.2.2.2.1,u.2⟩⟩
    have pm := closedInside m t cl
    have inc : inside W S ⊆ inside W T := fun _ i =>
      mem_filter.mpr ⟨(mem_filter.mp i).1,(mem_filter.mp i).2.trans sub⟩
    refine ⟨S :: D,?_⟩
    rw [Prefix]
    refine ⟨l,_,inside W T \ inside W S,d,⟨pm.1.part sdiff_subset,?_⟩,
      (union_sdiff_of_subset inc).symm⟩
    rw [complementVerts pm.1 inc,pm.2,(prefixPM d).2]
    ext; simp; tauto
  have start : visit ∅ := by
    refine ⟨[],?_⟩
    rw [Prefix]
    exact ⟨rfl,eq_empty_iff_forall_notMem.mpr fun e i => by
      have u := card_le_card (mem_filter.mp i).2
      rw [m.1.two _ (mem_filter.mp i).1,card_empty] at u; omega⟩
  have u := m.2.subset.trans sdiff_subset
  have last := c (fun S T => (S = ∅ ∨ BoundedShore G W X x y h S) →
    T ⊆ X → boundary W T = ∅ → visit S → visit T) step
    (fun _ _ _ z l r a b c d => r (.inr z) b c (l a z.1.1 z.1.2.2.2.2 d))
    (.inl rfl) (Subset.refl _) (fullBoundary m.1.two u) start
  unfold visit at last
  rwa [allInside u] at last

def ChainTest (G H : Edges V) (X : Finset V) (x y : V) (h : ℕ) (w : Finset V → ℕ) (n : ℕ) :=
  ∃ D v, DP G H X x y h w D X v n

theorem chainSound (p : ChainTest G H X x y h w n) :
    ∃ W, PM H (X \ {x,y}) W ∧ Score G X W h ∧ n ≤ gain w W := by
  obtain ⟨D,v,r⟩ := p
  obtain ⟨W,a,b,_,c⟩ := (dpExact _ _ _ _ _ _ _ _ _ _ _).mp r
  exact ⟨_,prefixPM a,b,c⟩

theorem chainComplete (m : PM H (X \ {x,y}) W) (ok : Score G X W h) (r : n ≤ gain w W)
    (c : Chain (BoundedShore G W X x y h) (width h) ∅ X) :
    ChainTest G H X x y h w n := by
  obtain ⟨D,d⟩ := chainPrefix m c
  exact ⟨D,_,(dpExact _ _ _ _ _ _ _ _ _ _ _).mpr ⟨W,d,ok,rfl,r⟩⟩

theorem elementaryTest (base : SplitFreeCase V h) (g : Simple G) (v : verts G ⊆ X)
    (p : Elementary G X) (i : x ∈ X) (j : y ∈ X) (n : x ≠ y) (sub : H ⊆ G)
    (w : Finset V → ℕ) (k : ℕ) :
    ChainTest G H X x y h w k ↔ ∃ W, PM H (X \ {x,y}) W ∧ Score G X W h ∧ k ≤ gain w W := by
  refine ⟨chainSound,?_⟩
  rintro ⟨W,m,ok,r⟩
  exact chainComplete m ok r (restoreWidth base g v p i j n ⟨m.1.mono sub,m.2⟩ ok)

end C3
