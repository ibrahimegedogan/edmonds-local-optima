module
public import Ports
public import PocketsGlobal

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z : V} {h k n : ℕ}


variable {H W : Edges V} {Z : Finset V} {w : Finset V → ℕ}

def Link (G : Edges V) (X S T : Finset V) :=
  S ⊂ T ∧ T ⊆ X ∧ (T \ S).card ≤ 12 ∧ (S = ∅ ∨ Tight G X S) ∧
    (boundary (Hgraph G X) S).card ≤ 16

def Layout (G H : Edges V) (X Z : Finset V) :
    List (Finset V) → Finset V → Edges V → Prop
  | [], T, W => T = ∅ ∧ W = ∅
  | S :: L, T, W => Link G X S T ∧ ∃ A B, Layout G H X Z L S A ∧
      PM H ((T \ S) \ Z) B ∧ W = A ∪ B

def Table (G H : Edges V) (X Z : Finset V) (w : Finset V → ℕ) :
    List (Finset V) → Finset V → Edges V → ℕ → Prop
  | [], T, U, n => T = ∅ ∧ U = ∅ ∧ n = 0
  | S :: L, T, U, n => Link G X S T ∧ ∃ P a B,
      Table G H X Z w L S P a ∧ PM H ((T \ S) \ Z) B ∧ Accept G X P B ∧
      U = marks G X T (P ∪ B) ∧ n ≤ a + gain w B

theorem layoutPM {L : List (Finset V)} (r : Layout G H X Z L T W) :
    PM H (T \ Z) W := by
  induction L generalizing T W with
  | nil =>
    rw [Layout] at r
    rw [r.1,r.2]
    exact ⟨blank _,by simp [verts]⟩
  | cons S L ih =>
    rw [Layout] at r
    obtain ⟨t,A,B,p,⟨b,v⟩,rfl⟩ := r
    obtain ⟨a,u⟩ := ih p
    have s := t.1.1
    refine ⟨a.merge b (by rw [u,v]; exact (disjoint_sdiff.mono_left sdiff_subset).mono_right sdiff_subset),?_⟩
    rw [joinVerts,u,v]
    ext; simp; grind

theorem localOutside (m : Match G B) (d : Disjoint (verts B) S) : ∀ e ∈ B, ¬e ⊆ S := by
  intro e i c
  obtain ⟨x,u⟩ := card_pos.mp (by rw [m.two _ i]; decide : 0 < e.card)
  exact disjoint_left.mp d (memV.mpr ⟨_,i,u⟩) (c u)

theorem stateStep (simple : Simple G) (link : Link G X S T)
    (a : PM H (S \ Z) A) (b : PM H ((T \ S) \ Z) B) (ok : ScoreOne G X A) :
    (ScoreOne G X (A ∪ B) ↔ Accept G X (marks G X S A) B) ∧
    marks G X T (A ∪ B) = marks G X T (marks G X S A ∪ B) ∧
    gain w (A ∪ B) = gain w A + gain w B := by
  have s := link.1.1
  have va := a.2.subset.trans sdiff_subset
  have vb : Disjoint (verts B) S := by
    rw [b.2]
    exact sdiff_disjoint.mono_left sdiff_subset
  have d := disjointEdges a.1 (vb.symm.mono_left va)
  have sum : gain w (A ∪ B) = gain w A + gain w B := sum_union d
  rcases link.2.2.2.1 with h|h
  · have u := a.1.count
    rw [a.2,h,empty_sdiff,card_empty] at u
    have e : A = ∅ := card_eq_zero.mp (by omega)
    rw [e]
    simp [marks,Accept,signals,gain]
  exact ⟨stepIff h (s.trans link.2.1) va ok (localOutside b.1 vb),
    propagate h (s.trans link.2.1) va s simple _,sum⟩

theorem tableIff (simple : Simple G) (H : Edges V) (X Z : Finset V) (w : Finset V → ℕ)
    (L : List (Finset V)) (T : Finset V) (U : Edges V) (n : ℕ) :
    Table G H X Z w L T U n ↔ ∃ W, Layout G H X Z L T W ∧ ScoreOne G X W ∧
      U = marks G X T W ∧ n ≤ gain w W := by
  induction L generalizing T U n with
  | nil => simp [Table,Layout,ScoreOne,marks,gain]
  | cons S L ih =>
    rw [Table]
    constructor
    · rintro ⟨link,P,r,B,t,b,ok,rfl,c⟩
      obtain ⟨A,l,v,rfl,u⟩ := (ih _ _ _).mp t
      obtain ⟨e,m,h⟩ := stateStep (w := w) simple link (layoutPM l) b v
      exact ⟨A ∪ B,by rw [Layout]; exact ⟨link,A,B,l,b,rfl⟩,e.mpr ok,m.symm,by omega⟩
    rintro ⟨W,l,q,rfl,c⟩
    rw [Layout] at l
    obtain ⟨link,A,B,r,b,rfl⟩ := l
    have v : ScoreOne G X A := fun _ i _ j => q _ (mem_union_left _ i) _ (mem_union_left _ j)
    obtain ⟨e,m,h⟩ := stateStep (w := w) simple link (layoutPM r) b v
    exact ⟨link,_,gain w A,B,(ih _ _ _).mpr ⟨_,r,v,rfl,le_rfl⟩,b,e.mp q,m,by omega⟩

theorem terminalIff (simple : Simple G) (H : Edges V) (X Z : Finset V) (w : Finset V → ℕ)
    (n : ℕ) : (∃ L, Table G H X Z w L X ∅ n) ↔
    ∃ L W, Layout G H X Z L X W ∧ PM H (X \ Z) W ∧ ScoreOne G X W ∧ n ≤ gain w W := by
  constructor
  · rintro ⟨L,t⟩
    obtain ⟨W,l,p,_,h⟩ := (tableIff simple _ _ _ _ _ _ _ _).mp t
    exact ⟨_,W,l,layoutPM l,p,h⟩
  rintro ⟨L,W,l,_,p,h⟩
  exact ⟨_,(tableIff simple _ _ _ _ _ _ _ _).mpr ⟨W,l,p,(finalEmpty _ _ _).symm,h⟩⟩


theorem markBound (S : Finset V) (W : Edges V) :
    marks G X S W ⊆ boundary (Hgraph G X) S := by
  intro e i
  obtain ⟨k,_,_,M,p,j,_⟩ := mem_filter.mp i
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(pmMax p).sub j,_,pmMax p,j⟩,(mem_filter.mp k).2⟩

theorem stateBound (small : (boundary (Hgraph G X) S).card ≤ 16) :
    ((boundary (Hgraph G X) S).powerset).card ≤ 2^16 ∧
    ∀ W, marks G X S W ∈ (boundary (Hgraph G X) S).powerset :=
  ⟨by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) small,
    fun W => mem_powerset.mpr (markBound S W)⟩

def Determines (R : Edges V) (U : Finset V) (x : V) :=
  ∀ S T, x ∈ S → x ∈ T → boundary R S = boundary R T →
    ∀ y ∈ U, y ∈ S ↔ y ∈ T

theorem growBasis (c : Connected G X) (_i : x ∈ X) (s : U ⊆ X) (j : x ∈ U)
    (r : A ⊆ G) (b : A.card < U.card) (p : Determines A U x) :
    ∃ R ⊆ G, R.card < X.card ∧ Determines R X x := by
  suffices ∀ n, ∀ U ⊆ X, X.card ≤ U.card + n → x ∈ U → ∀ A ⊆ G,
      A.card < U.card → Determines A U x → ∃ R ⊆ G, R.card < X.card ∧ Determines R X x from
    this X.card U s (by omega) j A r b p
  intro n
  induction n with
  | zero =>
    intro U u a _ R l h g
    have e := eq_of_subset_of_card_le u (by omega)
    subst U
    exact ⟨_,l,h,g⟩
  | succ n ih =>
    intro U u a v R l h g
    by_cases d : Closed G X U
    · have e := c.2 U d ⟨_,v⟩
      subst U
      exact ⟨_,l,h,g⟩
    have f : ¬∀ y ∈ U, ∀ z ∈ X, adj G y z → z ∈ U := fun q => d ⟨u,q⟩
    push Not at f
    obtain ⟨y,yu,z,zx,yz,zo⟩ := f
    have k := card_insert_of_notMem zo
    refine ih _ (insert_subset zx u) (by omega) (mem_insert_of_mem v)
      _ (insert_subset yz.2 l) ?_ ?_
    · have := card_insert_le ({y,z} : Finset V) R
      omega
    intro S T xs xt eq w k
    have old : boundary R S = boundary R T := by
      ext e
      have q : e ∈ boundary (insert {y,z} R) S ↔ e ∈ boundary (insert {y,z} R) T := by rw [eq]
      simp only [boundary,mem_filter,mem_insert] at q ⊢
      tauto
    rcases mem_insert.mp k with rfl|k
    · have q := g S T xs xt old y yu
      have t : ({y,w} : Finset V) ∈ boundary (insert {y,w} R) S ↔
          ({y,w} : Finset V) ∈ boundary (insert {y,w} R) T := by rw [eq]
      simp only [boundary,mem_filter,mem_insert_self,true_and,pairCross yz.1] at t
      tauto
    exact g S T xs xt old w k

theorem cutBasis (c : Connected G X) (i : x ∈ X) :
    ∃ R ⊆ G, R.card < X.card ∧ Determines R X x := by
  apply growBasis c i (singleton_subset_iff.mpr i) (mem_singleton_self _) (empty_subset _)
    (by simp)
  intro S T u v _ y j
  rw [mem_singleton.mp j]
  exact iff_of_true u v

def codes (R : Edges V) := (range 17).biUnion fun k => R.powersetCard k

theorem codeCount (R : Edges V) : (codes R).card ≤ ∑ k ∈ range 17, R.card.choose k := by
  unfold codes
  exact card_biUnion_le.trans (by simp [card_powersetCard])

theorem decodeUnique (p : Determines A X x) (s : S ⊆ X) (t : T ⊆ X)
    (i : x ∈ S) (j : x ∈ T) (eq : boundary A S = boundary A T) : S = T := by
  ext y
  exact ⟨fun l => (p S T i j eq y (s l)).mp l,fun l => (p S T i j eq y (t l)).mpr l⟩

theorem splitCode (has : HasPM G X) (m : PM G (X \ {x,y}) M)
    (i : x ∈ X) (j : y ∈ X) (d : x ≠ y) (low : ScoreOne G X M)
    (a : A ⊆ Hgraph G X) (sp : Split G M X S) :
    boundary A S ∈ codes A ∧ ScoreOne G X (boundary G S) := by
  have b := splitSixteen has m i j d sp low
  have h : boundary A S ⊆ boundary (Hgraph G X) S := filter_subset_filter _ a
  have k := (card_le_card h).trans b
  exact ⟨mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le k),
    mem_powersetCard.mpr ⟨filter_subset _ _,rfl⟩⟩,(tightIff sp.1 sp.2.1).mp sp.2.2.2.2.1⟩

end General
