module
public import SplitContraction

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {H : Edges V} {Z D : Finset V}

theorem otherShore (m : PM G (X \ {x,y}) M) (i : x ∈ X) (j : y ∈ X) (n : x ≠ y)
    (h : Split G M X S) : Split G M X (X \ S) := by
  have k := m.1.count
  rw [m.2,card_sdiff_of_subset (by simp [insert_subset_iff,i,j]),card_pair n] at k
  have u := card_le_card h.1
  have o := h.2.1
  have l := h.2.2.1
  refine ⟨sdiff_subset,by rw [card_sdiff_of_subset h.1]; omega,h.2.2.2.1,?_,?_,?_⟩
  · rw [show X \ (X \ S) = S by ext; simp; have := h.1; grind]
    exact l
  · intro F p
    rw [complementBoundary p.1.two p.2.subset,h.2.2.2.2.1 _ p]
  rw [complementBoundary m.1.two (m.2.subset.trans sdiff_subset),h.2.2.2.2.2]

inductive Span (G M : Edges V) (X : Finset V) (x y : V) : Finset V → Finset V → Prop
  | jump {S T : Finset V} (sub : S ⊆ T) (small : (T \ S).card ≤ 10) : Span G M X x y S T
  | join {S U T : Finset V} (cut : Split G M X U) (left : x ∈ U) (right : y ∉ U)
      (first : Span G M X x y S U) (last : Span G M X x y U T) : Span G M X x y S T

theorem spanSub (h : Span G M X x y S T) : S ⊆ T := by
  induction h with
  | jump s _ => exact s
  | join _ _ _ _ _ a b => exact a.trans b

theorem reverseSpan (m : PM G (X \ {x,y}) M) (i : x ∈ X) (j : y ∈ X) (n : x ≠ y)
    (h : Span G M X y x S T) : Span G M X x y (X \ T) (X \ S) := by
  induction h with
  | jump s b =>
    exact .jump (sdiff_subset_sdiff (Subset.refl _) s) ((card_le_card (by intro z; simp; grind)).trans b)
  | join c u v _ _ a b =>
    exact .join (otherShore m i j n c) (mem_sdiff.mpr ⟨i,v⟩) (fun t => (mem_sdiff.mp t).2 u) b a

theorem liftSplit (g : Simple G) (m : Match G M) (c : Split G M X S) (n : y ∉ S) (v : y ∈ X)
    (d : Split (foldGraph G X S y) (inside M S) (insert y S) U) (a : y ∉ U) :
    U ⊆ S ∧ Split G M X U := by
  have sub : U ⊆ S := fun _ i => (mem_insert.mp (d.1 i)).resolve_left fun l => a (l ▸ i)
  have w : insert y S ⊆ X := insert_subset v c.1
  refine ⟨sub,sub.trans c.1,d.2.1,d.2.2.1,d.2.2.2.1.trans
    (card_le_card (sdiff_subset_sdiff w (Subset.refl _))),
    liftTight g c.1 c.2.2.2.2.1 n sub d.2.1 d.2.2.2.2.1,?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro e j
  obtain ⟨l,t⟩ := mem_filter.mp j
  have f : ¬Disjoint e S := fun q => (mem_filter.mp (touchingCross j)).2 (q.mono_right sub)
  have a' : e ⊆ S := by
    have sm : e.card = 2 := m.two _ l
    obtain ⟨x,i,r⟩ := not_disjoint_iff.mp f
    exact (crossOrInside sm i r).resolve_right fun h =>
      (eq_empty_iff_forall_notMem.mp c.2.2.2.2.2 _) (mem_filter.mpr ⟨l,h⟩)
  exact (eq_empty_iff_forall_notMem.mp d.2.2.2.2.2 e) (mem_filter.mpr ⟨mem_filter.mpr ⟨l,a'⟩,t⟩)

theorem liftSpan (g : Simple G) (m : Match G M) (c : Split G M X S) (n : y ∉ S) (v : y ∈ X)
    (h : Span (foldGraph G X S y) (inside M S) (insert y S) x y U T) :
    Span G M X x y (U ∩ S) (T ∩ S) := by
  induction h with
  | jump s b =>
    exact .jump (inter_subset_inter s (Subset.refl _))
      ((card_le_card (by intro z; simp; grind)).trans b)
  | join d i j _ _ a b =>
    obtain ⟨s,q⟩ := liftSplit g m c n v d j
    rw [inter_eq_left.mpr s] at a b
    exact .join q i j a b

theorem fullSpan (g : Simple G) (v : verts G ⊆ X) (p : Elementary G X)
    (i : x ∈ X) (j : y ∈ X) (n : x ≠ y) (m : PM G (X \ {x,y}) M) (ok : ScoreOne G X M) :
    Span G M X x y ∅ X := by
  induction hx : X.card using Nat.strong_induction_on generalizing G X x y M with
  | ind k ih =>
    by_cases h : ∀ S, ¬Split G M X S
    · exact .jump (empty_subset _) (by rw [sdiff_empty]; exact sharpSlice g v p i j n m ok h)
    push Not at h
    obtain ⟨S,c⟩ := h
    have oriented : ∃ U, Split G M X U ∧ x ∈ U ∧ y ∉ U := by
      rcases (pairCross n).mp (splitSeparates m i j n c.1 c.2.1 c.2.2.2.2.2) with l|l
      · exact ⟨_,c,l⟩
      exact ⟨_,otherShore m i j n c,mem_sdiff.mpr ⟨i,l.2⟩,by simp [l.1]⟩
    obtain ⟨U,h,a,b⟩ := oriented
    have half (S : Finset V) (x y : V) (cut : Split G M X S) (t : x ∈ S) (u : y ∉ S)
        (j : y ∈ X) (m : PM G (X \ {x,y}) M) : Span G M X x y ∅ S := by
      have sz := cut.2.2.2.1
      rw [card_sdiff_of_subset cut.1] at sz
      have lt : (insert y S).card < k := by rw [card_insert_of_notMem u]; omega
      have l := cut.2.2.2.2.1
      have pm : PM (foldGraph G X S y) ((insert y S) \ {x,y}) (inside M S) := by
        have r := witnessInterior m cut.1 u cut.2.2.2.2.2
        exact ⟨⟨(filter_subset_filter _ m.1.sub).trans (foldInside g X),r.1.two,r.1.uniq⟩,
          by rw [r.2]; ext; simp; grind⟩
      have r := ih _ lt (contractSimple (localSimple g X S) u) (contractAll _ S y)
        (foldElementary g cut.1 l u p) (mem_insert_of_mem t) (mem_insert_self _ _)
        (fun e => u (e ▸ t)) pm (foldScore g cut.1 l u p.1 ok) rfl
      have z := liftSpan g m.1 cut u j r
      rw [empty_inter,inter_eq_right.mpr (subset_insert _ _)] at z
      exact z
    have z := half (X \ U) y x (otherShore m i j n h) (mem_sdiff.mpr ⟨j,b⟩)
      (by simp [a]) i (by rw [pair_comm]; exact m)
    have w := reverseSpan m i j n z
    rw [show X \ (X \ U) = U by ext; simp; have := h.1; grind,sdiff_empty] at w
    exact .join h a b (half U x y h a b j m) w



def Narrow (G M : Edges V) (X : Finset V) : List (Finset V) → Finset V → Prop
  | [], T => T = ∅
  | S :: L, T => Narrow G M X L S ∧ (T \ S).card ≤ 10 ∧
      (S = ∅ ∨ (Split G M X S ∧ (endsOn (Hgraph G X) S).card ≤ 4 ∧
        (endsOn (Hgraph G X) (X \ S)).card ≤ 4 ∧ (boundary (Hgraph G X) S).card ≤ 16))

theorem closedInside (m : PM H (X \ Z) M) (s : S ⊆ X)
    (cl : boundary M S = ∅) : PM H (S \ Z) (inside M S) := by
  refine ⟨m.1.part (filter_subset _ _),?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨e,j,v⟩ := memV.mp h
    obtain ⟨i,u⟩ := mem_filter.mp j
    exact mem_sdiff.mpr ⟨u v,(mem_sdiff.mp (m.2.subset (memV.mpr ⟨_,i,v⟩))).2⟩
  intro h
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  obtain ⟨e,j,v⟩ := memV.mp (m.2.symm.subset (mem_sdiff.mpr ⟨s a,b⟩))
  exact memV.mpr ⟨e,mem_filter.mpr ⟨j,(crossOrInside (m.1.two _ j) v a).resolve_right
    (fun c => (eq_empty_iff_forall_notMem.mp cl e) (mem_filter.mpr ⟨j,c⟩))⟩,v⟩

theorem spanLayout (p : HasPM G X) (i : x ∈ X) (j : y ∈ X) (n : x ≠ y)
    (m : PM G (X \ {x,y}) M) (sel : PM H (X \ {x,y}) M) (ok : ScoreOne G X M)
    (h : Span G M X x y S T) (s : S = ∅ ∨ Split G M X S)
    (t : T ⊆ X) (cl : boundary M T = ∅)
    (start : ∃ L, Narrow G M X L S ∧ Layout G H X {x,y} L S (inside M S)) :
    ∃ L, Narrow G M X L T ∧ Layout G H X {x,y} L T (inside M T) := by
  induction h with
  | join cut _ _ _ _ left right =>
    exact right (.inr cut) t cl (left s cut.1 cut.2.2.2.2.2 start)
  | @jump S T sub small =>
    by_cases eq : S = T
    · exact eq ▸ start
    obtain ⟨L,a,b⟩ := start
    have u : S = ∅ ∨ (Split G M X S ∧ (endsOn (Hgraph G X) S).card ≤ 4 ∧
        (endsOn (Hgraph G X) (X \ S)).card ≤ 4 ∧ (boundary (Hgraph G X) S).card ≤ 16) := by
      rcases s with e|d
      · exact .inl e
      have v := otherShore m i j n d
      have m' : PM G (X \ {y,x}) M := by rw [pair_comm]; exact m
      refine .inr ⟨d,?_,?_,splitSixteen p m i j n d ok⟩
      · rcases (pairCross n).mp (splitSeparates m i j n d.1 d.2.1 d.2.2.2.2.2) with l|l
        · exact interfaceFour p m d.1 l.1 l.2 d.2.2.2.2.1 d.2.2.2.2.2 ok
        exact interfaceFour p m' d.1 l.1 l.2 d.2.2.2.2.1 d.2.2.2.2.2 ok
      rcases (pairCross n).mp (splitSeparates m i j n v.1 v.2.1 v.2.2.2.2.2) with l|l
      · exact interfaceFour p m v.1 l.1 l.2 v.2.2.2.2.1 v.2.2.2.2.2 ok
      exact interfaceFour p m' v.1 l.1 l.2 v.2.2.2.2.1 v.2.2.2.2.2 ok
    have count : (boundary (Hgraph G X) S).card ≤ 16 := by
      rcases u with e|h
      · have z : boundary (Hgraph G X) ∅ = ∅ := eq_empty_iff_forall_notMem.mpr fun f h =>
          by have l := (mem_filter.mp h).2; simp [crosses] at l
        rw [e,z,card_empty]; decide
      exact h.2.2.2
    have link : Link G X S T := ⟨Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩,t,by omega,
      s.imp_right (fun c => c.2.2.2.2.1),count⟩
    have pm := closedInside sel t cl
    have inc : inside M S ⊆ inside M T := fun _ l => mem_filter.mpr
      ⟨(mem_filter.mp l).1,(mem_filter.mp l).2.trans sub⟩
    refine ⟨S :: L,by rw [Narrow]; exact ⟨a,small,u⟩,?_⟩
    rw [Layout]
    refine ⟨link,_,inside M T \ inside M S,b,⟨pm.1.part sdiff_subset,?_⟩,
      (union_sdiff_of_subset inc).symm⟩
    rw [complementVerts pm.1 inc,pm.2,(layoutPM b).2]
    ext; simp; tauto

theorem layoutExists (g : Simple G) (v : verts G ⊆ X) (p : Elementary G X)
    (i : x ∈ X) (j : y ∈ X) (n : x ≠ y) (m : PM G (X \ {x,y}) M)
    (sel : PM H (X \ {x,y}) M) (ok : ScoreOne G X M) :
    ∃ L, Narrow G M X L X ∧ Layout G H X {x,y} L X M := by
  have a : inside M ∅ = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e k
    have b := card_le_card (mem_filter.mp k).2
    rw [m.1.two _ (mem_filter.mp k).1,card_empty] at b
    omega
  have h : inside M X = M := filter_true_of_mem fun e k => fun _ l =>
    (mem_sdiff.mp (m.2.subset (memV.mpr ⟨_,k,l⟩))).1
  have cl : boundary M X = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e l
    obtain ⟨k,c⟩ := mem_filter.mp l
    exact crossesOutside (m.1.two _ k) c (mem_filter.mp (h.symm ▸ k : e ∈ inside M X)).2
  have q := spanLayout p.1 i j n m sel ok (fullSpan g v p i j n m ok) (.inl rfl)
    (Subset.refl _) cl ⟨[],by simp [Narrow],by simp [Layout,a]⟩
  rw [h] at q
  exact q

theorem boundedTerminal (g : Simple G) (v : verts G ⊆ X) (p : Elementary G X)
    (i : x ∈ X) (j : y ∈ X) (n : x ≠ y) (sub : H ⊆ G) (w : Finset V → ℕ) (k : ℕ) :
    (∃ L, Table G H X {x,y} w L X ∅ k) ↔
      ∃ M, PM H (X \ {x,y}) M ∧ ScoreOne G X M ∧ k ≤ gain w M := by
  rw [terminalIff g]
  constructor
  · rintro ⟨_,M,_,m,t⟩
    exact ⟨M,m,t⟩
  rintro ⟨M,m,t,b⟩
  obtain ⟨L,_,a⟩ := layoutExists g v p i j n ⟨m.1.mono sub,m.2⟩ m t
  exact ⟨L,M,a,m,t,b⟩

end General
