module
public import Intervals
public import PathGaps

@[expose] public section
noncomputable section
open Classical Finset
namespace TopEnd
namespace Line
variable {G F M : Edges ℕ} {t n i j k l x y : ℕ} {D : ℕ → ℕ → Prop}

/-- Both pair indices start at zero. The path has vertices 0 through 2t-1. -/
def chords (i j k l x y : ℕ) :=
  line x y ∨ (x=2*i ∧ y=2*j) ∨ (x=2*k+1 ∧ y=2*l+1)

def ordered (i j k l : ℕ) := i ≤ k ∧ k < j ∧ j ≤ l

def saving (i j k l : ℕ) :=
  if ordered i j k l then (k-i)+(l-j) else 0

theorem pathBase (p : ∀ a b, a < b → b < 2*t → line a b → D a b) :
    MaxM (graph (2*t) D) (graph (2*t) even) ∧ nu (graph (2*t) D) = t ∧
    Match (graph (2*t) D) (graph (2*t) odd) := by
  obtain ⟨m,h⟩ := diagonal (D:=D) (n:=t) fun a b l r e => p a b l r e.1
  exact ⟨m,h,graphMatch (fun a b l r e => p a b l r e.1) (by unfold odd; intros; omega)⟩

theorem pathSum (pos : 0 < t) (p : ∀ a b, a < b → b < 2*t → line a b → D a b) :
    ell (graph (2*t) D) (graph (2*t) odd) +
      best (graph (2*t) D) (nu (graph (2*t) D)) (graph (2*t) odd) = t := by
  obtain ⟨_,h,m⟩ := pathBase p
  have s := oddCard pos
  have q := overlapSum m (by omega)
  rw [show (graph (2*t) odd).card+1=nu (graph (2*t) D) by omega] at q
  exact q.trans h

/-- Among perfect matchings on a line, the long edges determine all
    remaining edges. Test successive adjacent pairs from left to right. -/
theorem uniqueRuns (f : MaxM (graph (2*t) D) F) (m : MaxM (graph (2*t) D) M)
    (h : nu (graph (2*t) D) = t)
    (same : ∀ a b, a+1 < b → b < 2*t →
      (({a,b} : Finset ℕ) ∈ F ↔ ({a,b} : Finset ℕ) ∈ M)) : F=M := by
  have step {A B : Edges ℕ} (u : MaxM (graph (2*t) D) A) (v : MaxM (graph (2*t) D) B)
      (long : ∀ a b, a+1 < b → b < 2*t →
        (({a,b} : Finset ℕ) ∈ B → ({a,b} : Finset ℕ) ∈ A))
      (x : ℕ) (l : x+1 < 2*t)
      (prev : ∀ z < x, ({z,z+1} : Finset ℕ) ∈ B → ({z,z+1} : Finset ℕ) ∈ A)
      (e : ({x,x+1} : Finset ℕ) ∈ A) : ({x,x+1} : Finset ℕ) ∈ B := by
    obtain ⟨a,b,ab,r,_,q,w⟩ := incident v.toMatch (by rw [v.size,h]) (x:=x) (by omega)
    by_cases z : a+1 < b
    · exact ((consecutive u.toMatch e).1 ⟨_,_,z,long _ _ z r q,w⟩).elim
    have eq : b=a+1 := by omega
    subst b
    rcases w with rfl|rfl
    · exact q
    have := clash u.toMatch e (prev a (by omega) q) (by omega) ab (by omega)
    omega
  have adj (x : ℕ) (l : x+1 < 2*t) :
      ({x,x+1} : Finset ℕ) ∈ F ↔ ({x,x+1} : Finset ℕ) ∈ M := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      exact ⟨step f m (fun a b p q => (same a b p q).mpr) x l
          (fun z s => (ih z s (by omega)).mpr),
        step m f (fun a b p q => (same a b p q).mp) x l
          (fun z s => (ih z s (by omega)).mp)⟩
  apply eq_of_subset_of_card_le _ (by rw [f.size,m.size])
  intro e u
  obtain ⟨a,b,l,r,_,rfl⟩ := graphMem.mp (f.sub u)
  by_cases z : a+1 < b
  · exact (same _ _ z r).mp u
  rw [show b=a+1 by omega] at u ⊢
  exact (adj a (by omega)).mp u

theorem chordBase (t i j k l : ℕ) :
    MaxM (graph (2*t) (chords i j k l)) (graph (2*t) even) ∧
      nu (graph (2*t) (chords i j k l)) = t :=
  diagonal fun _ _ _ _ e => .inl e.1

/-- The first and last gaps rule out a lone chord. The gap between
    the two even endpoints rules out the last nonalternating order. -/
theorem chordOrder (ij : i < j) (jt : j < t) (kl : k < l) (lt : l < t)
    (m : MaxM (graph (2*t) (chords i j k l)) F) :
    F = graph (2*t) even ∨
    (ordered i j k l ∧ ({2*i,2*j} : Finset ℕ) ∈ F ∧ ({2*k+1,2*l+1} : Finset ℕ) ∈ F) := by
  have h := (chordBase t i j k l).2
  have size : 2*F.card = 2*t := by rw [m.size,h]
  have ends (x : ℕ) (u : hole F x) :
      ((x=2*i ∨ x=2*j) ∧ ({2*i,2*j} : Finset ℕ) ∈ F) ∨
      ((x=2*k+1 ∨ x=2*l+1) ∧ ({2*k+1,2*l+1} : Finset ℕ) ∈ F) := by
    obtain ⟨a,b,v,e,w⟩ := u
    have r := mem_range.mp (graphBound _ _ (memV.mpr ⟨_,m.sub e,
      (by simp : b ∈ ({a,b} : Finset ℕ))⟩))
    rcases (pairMem (by omega : a < b) r).mp (m.sub e) with q|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · unfold line at q
      omega
    · exact .inl ⟨w,e⟩
    exact .inr ⟨w,e⟩
  have first (b : ({2*k+1,2*l+1} : Finset ℕ) ∈ F) :
      i ≤ k ∧ ({2*i,2*j} : Finset ℕ) ∈ F := by
    by_contra bad
    have z := gapParity m.toMatch size (k:=0) (l:=2*k+1) (by omega) (.inl rfl)
      (by omega) (.inr ⟨2*k+1,2*l+1,by omega,b,.inl rfl⟩) (by
        intro x _ r u
        rcases ends x u with ⟨w,e⟩|⟨w,_⟩
        · exact bad ⟨by omega,e⟩
        omega)
    omega
  have last (a : ({2*i,2*j} : Finset ℕ) ∈ F) :
      j ≤ l ∧ ({2*k+1,2*l+1} : Finset ℕ) ∈ F := by
    by_contra bad
    have z := gapParity m.toMatch size (k:=2*j+1) (l:=2*t) (by omega)
      (.inr ⟨2*i,2*j,by omega,a,.inr (by omega)⟩) le_rfl (.inl rfl) (by
        intro x r _ u
        rcases ends x u with ⟨w,_⟩|⟨w,e⟩
        · omega
        exact bad ⟨by omega,e⟩)
    omega
  by_cases a : ({2*i,2*j} : Finset ℕ) ∈ F
  · obtain ⟨jl,b⟩ := last a
    have ik := (first b).1
    refine .inr ⟨⟨ik,?_,jl⟩,a,b⟩
    by_contra! ge
    have z := gapParity m.toMatch size (k:=2*i+1) (l:=2*j) (by omega)
      (.inr ⟨2*i,2*j,by omega,a,.inl (by omega)⟩) (by omega)
      (.inr ⟨2*i,2*j,by omega,a,.inr rfl⟩) (by
        intro x v w u
        rcases ends x u with ⟨q,_⟩|⟨q,_⟩ <;> omega)
    omega
  refine .inl (rigid m h ?_)
  intro x u
  rcases ends x u with ⟨_,e⟩|⟨_,e⟩
  · exact a e
  exact a (first e).2

/-- The two chords split the path into five runs. Runs two and four
    start at odd vertices, so these are exactly the retained old edges. -/
def splice (i j k l x y : ℕ) :=
  (x=2*i ∧ y=2*j) ∨ (x=2*k+1 ∧ y=2*l+1) ∨
  (even x y ∧ (x < 2*i ∨ (2*k+2 ≤ x ∧ x < 2*j) ∨ 2*l+2 ≤ x)) ∨
  (odd x y ∧ ((2*i < x ∧ x < 2*k+1) ∨ (2*j < x ∧ x < 2*l+1)))

set_option maxHeartbeats 700000 in
theorem spliceMax (o : ordered i j k l) (lt : l < t) :
    MaxM (graph (2*t) (chords i j k l)) (graph (2*t) (splice i j k l)) := by
  unfold ordered at o
  have m : Match (graph (2*t) (chords i j k l)) (graph (2*t) (splice i j k l)) := by
    apply graphMatch
    · rintro a b _ _ (d|d|d|d)
      · exact .inr (.inl d)
      · exact .inr (.inr d)
      · exact .inl d.1.1
      exact .inl d.1.1
    intro a b c d u v p w z q h
    unfold splice even odd at p q
    rcases p with p|p|p|p <;> rcases q with q|q|q|q <;> omega
  refine (graphMax m ?_).1
  intro x h
  by_cases a : x=2*i ∨ x=2*j
  · exact ⟨2*i,2*j,by omega,by omega,.inl ⟨rfl,rfl⟩,a⟩
  by_cases b : x=2*k+1 ∨ x=2*l+1
  · exact ⟨2*k+1,2*l+1,by omega,by omega,.inr (.inl ⟨rfl,rfl⟩),b⟩
  by_cases d : (2*i < x ∧ x < 2*k+1) ∨ (2*j < x ∧ x < 2*l+1)
  · exact ⟨x-1-(x-1)%2+1,x-1-(x-1)%2+1+1,by omega,by omega,
      .inr (.inr (.inr ⟨⟨rfl,by omega⟩,by omega⟩)),by omega⟩
  exact ⟨x-x%2,x-x%2+1,by omega,by omega,
    .inr (.inr (.inl ⟨⟨rfl,by omega⟩,by omega⟩)),by omega⟩

theorem chordEnumeration (ij : i < j) (jt : j < t) (kl : k < l) (lt : l < t) :
    MaxM (graph (2*t) (chords i j k l)) F ↔ F = graph (2*t) even ∨
      (ordered i j k l ∧ F = graph (2*t) (splice i j k l)) := by
  constructor
  · intro f
    rcases chordOrder ij jt kl lt f with d|⟨o,a,b⟩
    · exact .inl d
    refine .inr ⟨o,uniqueRuns f (spliceMax o lt) (chordBase t i j k l).2 ?_⟩
    intro u v w z
    have uv : u < v := by omega
    rw [pairMem uv z]
    constructor
    · intro e
      have p := (pairMem uv z).mp (f.sub e)
      rcases p with p|p|p
      · unfold line at p
        omega
      · exact .inl p
      exact .inr (.inl p)
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨⟨q,_⟩,_⟩|⟨⟨q,_⟩,_⟩)
    · exact a
    · exact b
    · omega
    omega
  rintro (rfl|⟨o,rfl⟩)
  · exact (chordBase t i j k l).1
  exact spliceMax o lt

theorem spliceOverlap (o : ordered i j k l) (lt : l < t) :
    (graph (2*t) (splice i j k l) ∩ graph (2*t) odd).card = (k-i)+(l-j) := by
  unfold ordered at o
  let edge := fun z : ℕ => ({2*z+1,2*z+2} : Finset ℕ)
  have inj : Function.Injective edge := by
    intro a b eq
    have p := eq.subset (show 2*a+1 ∈ edge a by simp [edge])
    simp only [edge,mem_insert,mem_singleton] at p
    omega
  have eq : graph (2*t) (splice i j k l) ∩ graph (2*t) odd =
      ((range k \ range i) ∪ (range l \ range j)).image edge := by
    ext e
    simp only [mem_inter,mem_image,mem_union,mem_sdiff,mem_range]
    constructor
    · rintro ⟨u,v⟩
      obtain ⟨x,y,r,h,⟨d,p⟩,rfl⟩ := graphMem.mp v
      have g := (pairMem r h).mp u
      unfold splice even odd at g
      refine ⟨x/2,by omega,?_⟩
      unfold edge
      rw [show 2*(x/2)+1=x by omega,show 2*(x/2)+2=y by omega]
    rintro ⟨z,h,rfl⟩
    unfold edge
    rw [pairMem (by omega) (by omega),pairMem (by omega) (by omega)]
    exact ⟨.inr (.inr (.inr ⟨⟨rfl,by omega⟩,by omega⟩)),rfl,by omega⟩
  have dis : Disjoint (range k \ range i) (range l \ range j) := by
    apply disjoint_left.mpr
    simp only [mem_sdiff,mem_range]
    intros
    omega
  rw [eq,card_image_of_injective _ inj,card_union_of_disjoint dis,
    card_sdiff_of_subset (range_mono o.1),card_sdiff_of_subset (range_mono o.2.2)]
  simp

theorem chordSaving (ij : i < j) (jt : j < t) (kl : k < l) (lt : l < t) :
    best (graph (2*t) (chords i j k l)) t (graph (2*t) odd) = saving i j k l := by
  have n := (chordBase t i j k l).2
  obtain ⟨F,f,h⟩ := lineMaximum (graph (2*t) (chords i j k l)) (graph (2*t) odd)
  rw [n] at h
  rcases (chordEnumeration ij jt kl lt).mp f with rfl|⟨o,rfl⟩
  · rw [disjoint_iff_inter_eq_empty.mp (disjointShifts _),card_empty] at h
    unfold saving
    split
    next o =>
      have v := lineLower (spliceMax o lt) (graph (2*t) odd)
      rw [n,spliceOverlap o lt] at v
      omega
    next => exact h.symm
  rw [saving,ite_eq_left o,← h,spliceOverlap o lt]

/-- Exact repair cost, including the zero-saving boundary cases. -/
theorem chordCost (ij : i < j) (jt : j < t) (kl : k < l) (lt : l < t) :
    ell (graph (2*t) (chords i j k l)) (graph (2*t) odd) =
      t - (if i ≤ k ∧ k < j ∧ j ≤ l then (k-i)+(l-j) else 0) := by
  have q := pathSum (t:=t) (D:=chords i j k l) (by omega) (fun _ _ _ _ h => .inl h)
  rw [(chordBase t i j k l).2,chordSaving ij jt kl lt] at q
  unfold saving ordered at q
  split <;> split at q <;> omega

/-- A repair in a subgraph still works when more edges are available. -/
theorem repairMono (m : Match G M) (small : M.card < nu G) (sub : G ⊆ F) :
    ell F M ≤ ell G M := by
  obtain ⟨A,p,z⟩ := shortest m small
  have q : Aug F M A := ⟨p.valid.mono sub,p.gain,p.minimal⟩
  exact q.bound.trans_eq z

theorem chordObstruction (ij : i < j) (jt : j < t) (kl : k < l) (lt : l < t)
    (sub : graph (2*t) (chords i j k l) ⊆ G) :
    ell G (graph (2*t) odd) ≤ t - saving i j k l := by
  obtain ⟨_,h,m⟩ := pathBase (t:=t) (D:=chords i j k l) (fun _ _ _ _ z => .inl z)
  have u := repairMono m (by rw [h,oddCard (by omega)]; omega) sub
  rw [chordCost ij jt kl lt] at u
  unfold saving ordered
  split <;> split at u <;> omega

/-- Either single same-parity chord is covered by the zero-saving
    case in which both chords join the same two pairs. -/
theorem singleChord (ij : i < j) (jt : j < t) (p : ℕ) (hp : p ≤ 1) :
    ell (graph (2*t) (fun x y => line x y ∨ (x=2*i+p ∧ y=2*j+p)))
      (graph (2*t) odd) = t := by
  let E := fun x y => line x y ∨ (x=2*i+p ∧ y=2*j+p)
  have path : ∀ a b, a < b → b < 2*t → line a b → E a b := fun _ _ _ _ z => .inl z
  obtain ⟨_,h,m⟩ := pathBase path
  have sub : graph (2*t) E ⊆ graph (2*t) (chords i j i j) := by
    apply graphSub
    unfold E chords line
    intros
    omega
  have u := repairMono m (by rw [h,oddCard (by omega)]; omega) sub
  have b := pathSum (by omega) path
  rw [chordCost ij jt ij jt] at u
  rw [ite_eq_left (show i ≤ i ∧ i < j ∧ j ≤ j from ⟨le_rfl,ij,le_rfl⟩)] at u
  change ell (graph (2*t) E) (graph (2*t) odd) = t
  omega

def bridge (i j x y : ℕ) :=
  (x=2*i ∧ y=2*j+1) ∨ (even x y ∧ (x < 2*i ∨ 2*j+1 < x)) ∨
  (odd x y ∧ 2*i < x ∧ x < 2*j+1)

theorem forwardJump (ij : i < j) (jt : j < t)
    (p : ∀ a b, a < b → b < 2*t → line a b → D a b) (edge : D (2*i) (2*j+1)) :
    ell (graph (2*t) D) (graph (2*t) odd) < t := by
  have m : Match (graph (2*t) D) (graph (2*t) (bridge i j)) := by
    apply graphMatch
    · rintro x y l r (⟨rfl,rfl⟩|d|d)
      · exact edge
      · exact p x y l r d.1.1
      exact p x y l r d.1.1
    unfold bridge even odd
    intros
    omega
  have f : MaxM (graph (2*t) D) (graph (2*t) (bridge i j)) := by
    refine (graphMax m ?_).1
    intro x hx
    by_cases a : x=2*i ∨ x=2*j+1
    · exact ⟨2*i,2*j+1,by omega,by omega,.inl ⟨rfl,rfl⟩,a⟩
    by_cases b : 2*i < x ∧ x < 2*j+1
    · exact ⟨x-1-(x-1)%2+1,x-1-(x-1)%2+1+1,by omega,by omega,
        .inr (.inr ⟨⟨rfl,by omega⟩,by omega,by omega⟩),by omega⟩
    exact ⟨x-x%2,x-x%2+1,by omega,by omega,
      .inr (.inl ⟨⟨rfl,by omega⟩,by omega⟩),by omega⟩
  have e : (graph (2*t) (bridge i j) ∩ graph (2*t) odd).Nonempty := by
    refine ⟨{2*i+1,2*i+2},mem_inter.mpr ?_⟩
    rw [pairMem (by omega) (by omega),pairMem (by omega) (by omega)]
    exact ⟨.inr (.inr ⟨⟨rfl,by omega⟩,by omega,by omega⟩),rfl,by omega⟩
  have := (card_pos.mpr e).trans_le (lineLower f (graph (2*t) odd))
  have := pathSum (by omega) p
  omega

/-- The four-vertex graph has a perfect matching and at least two
    distinct neighbors per vertex, yet its middle edge is forbidden. -/
theorem leaflessFour :
    let H := graph 4 (chords 0 1 0 1)
    nu H = 2 ∧ MaxM H (graph 4 even) ∧
    (∀ x < 4, ∃ y z : ℕ, y ≠ z ∧ ({x,y} : Finset ℕ) ∈ H ∧ ({x,z} : Finset ℕ) ∈ H) ∧
    ¬Allowed H {1,2} ∧ ell H {{1,2}} = 2 ∧ R H = 2 := by
  let H := graph 4 (chords 0 1 0 1)
  obtain ⟨base,n⟩ := chordBase 2 0 1 0 1
  have e : ({1,2} : Finset ℕ) ∈ graph 4 odd := graphMem.mpr ⟨1,2,by decide,by decide,⟨rfl,rfl⟩,rfl⟩
  have eq : graph (2*2) odd = {{1,2}} :=
    Eq.symm (eq_of_subset_of_card_le (singleton_subset_iff.mpr e)
      (by rw [oddCard (by decide),card_singleton]))
  have cost := chordCost (i:=0) (j:=1) (k:=0) (l:=1) (t:=2)
    (by decide) (by decide) (by decide) (by decide)
  rw [eq] at cost
  change ell H {{1,2}} = 2 at cost
  have no : ¬Allowed H {1,2} := by
    rintro ⟨F,f,u⟩
    rcases (chordEnumeration (i:=0) (j:=1) (k:=0) (l:=1) (t:=2)
      (by decide) (by decide) (by decide) (by decide)).mp f with rfl|⟨_,rfl⟩
    · exact disjoint_left.mp (disjointShifts 4) u e
    have := (pairMem (by decide : 1 < 2) (by decide : 2 < 2*2)).mp u
    unfold splice even odd at this
    omega
  refine ⟨n,base,?_,no,cost,?_⟩
  · have adj (u v : ℕ) (a : u < v) (b : v < 4) (d : v ≤ u+2) :
        ({u,v} : Finset ℕ) ∈ H := by
      apply (pairMem a b).mpr
      unfold chords line
      omega
    intro x r
    by_cases low : x < 2
    · exact ⟨x+1,x+2,by omega,adj _ _ (by omega) (by omega) (by omega),
        adj _ _ (by omega) (by omega) (by omega)⟩
    refine ⟨x-1,x-2,by omega,?_,?_⟩ <;> rw [pair_comm] <;>
      exact adj _ _ (by omega) (by omega) (by omega)
  have m : Match H {{1,2}} := by
    rw [← eq]
    exact (pathBase (t:=2) (D:=chords 0 1 0 1) (fun _ _ _ _ z => .inl z)).2.2
  have h : 1 < R H := Riff.mpr ⟨_,m,by rw [card_singleton]; exact n.symm,by rw [cost]; decide⟩
  have u : R H ≤ 2 := (Rle H).trans_eq n
  change R H = 2
  omega

def multi (x y : ℕ) := chords 0 1 1 3 x y ∨ (x=1 ∧ y=4)

def multiPM (x y : ℕ) :=
  (x=0 ∧ y=2) ∨ (x=1 ∧ y=4) ∨ (x=3 ∧ y=7) ∨ (x=5 ∧ y=6)

theorem multiMax : MaxM (graph 8 multi) (graph 8 multiPM) := by
  have m : Match (graph (2*4) multi) (graph (2*4) multiPM) := by
    apply graphMatch
    · unfold multi multiPM chords line
      intros
      omega
    unfold multiPM
    intros
    omega
  refine (graphMax m ?_).1
  intro x l
  rcases (show (x=0 ∨ x=2) ∨ (x=1 ∨ x=4) ∨ (x=3 ∨ x=7) ∨ (x=5 ∨ x=6) by omega)
    with h|h|h|h
  · exact ⟨0,2,by decide,by decide,.inl ⟨rfl,rfl⟩,h⟩
  · exact ⟨1,4,by decide,by decide,.inr (.inl ⟨rfl,rfl⟩),h⟩
  · exact ⟨3,7,by decide,by decide,.inr (.inr (.inl ⟨rfl,rfl⟩)),h⟩
  exact ⟨5,6,by decide,by decide,.inr (.inr (.inr ⟨rfl,rfl⟩)),h⟩

/-- Mates of 0 and 7 exclude at least two of the three old edges. -/
theorem multiBound (f : MaxM (graph 8 multi) F) : (F ∩ graph 8 odd).card ≤ 1 := by
  have n : nu (graph 8 multi) = 4 :=
    (pathBase (t:=4) (D:=multi) (fun _ _ _ _ z => .inl (.inl z))).2.1
  have h : 2*F.card=8 := by rw [f.size,n]
  obtain ⟨a,b,ab,_,p,u,w⟩ := incident f.toMatch h (x:=0) (by decide)
  obtain ⟨c,d,cd,r,q,v,z⟩ := incident f.toMatch h (x:=7) (by decide)
  unfold multi chords line at p q
  have left : a=0 ∧ (b=1 ∨ b=2) := by omega
  have right : d=7 ∧ (c=3 ∨ c=6) := by omega
  clear p q
  have only : F ∩ graph 8 odd ⊆ {if c=3 then {5,6} else {3,4}} := by
    intro e g
    obtain ⟨s,t⟩ := mem_inter.mp g
    obtain ⟨x,y,l,k,⟨i,j⟩,rfl⟩ := graphMem.mp t
    have ne : x ≠ b ∧ y ≠ b := by
      by_contra bad
      have := clash f.toMatch s u l ab (by omega)
      omega
    have nc : x ≠ c ∧ y ≠ c := by
      by_contra bad
      have := clash f.toMatch s v l cd (by omega)
      omega
    rw [mem_singleton]
    split
    · rw [show x=5 by omega,show y=6 by omega]
    rw [show x=3 by omega,show y=4 by omega]
  exact (card_le_card only).trans_eq (card_singleton _)

/-- Adding 14 to the path with chords 02 and 37 lowers cost from four
    to three, even though there is still no forward jump. -/
theorem multiEight :
    let M : Edges ℕ := {{1,2},{3,4},{5,6}}
    nu (graph 8 multi) = 4 ∧ Match (graph 8 multi) M ∧
    (∀ x y, x%2=0 → y%2=1 → multi x y → y=x+1) ∧
    ell (graph 8 (chords 0 1 1 3)) M = 4 ∧ ell (graph 8 multi) M = 3 := by
  let M : Edges ℕ := {{1,2},{3,4},{5,6}}
  have eq : graph (2*4) odd = M := by
    symm
    apply eq_of_subset_of_card_le
    · intro e g
      simp only [M,mem_insert,mem_singleton] at g
      rcases g with rfl|rfl|rfl <;> rw [pairMem (by decide) (by decide)] <;> exact ⟨rfl,rfl⟩
    rw [oddCard (by decide)]
    decide
  have p : ∀ a b, a < b → b < 2*4 → line a b → multi a b :=
    fun _ _ _ _ z => .inl (.inl z)
  obtain ⟨_,n,m⟩ := pathBase p
  change _ ∧ Match _ M ∧ _ ∧ ell _ M = 4 ∧ ell _ M = 3
  refine ⟨n,eq ▸ m,?_,?_,?_⟩
  · unfold multi chords line
    intros
    omega
  · have q := chordCost (i:=0) (j:=1) (k:=1) (l:=3) (t:=4)
      (by decide) (by decide) (by decide) (by decide)
    rw [eq] at q
    exact q
  have q := pathSum (by decide) p
  obtain ⟨F,f,h⟩ := lineMaximum (graph 8 multi) (graph 8 odd)
  have b := multiBound f
  have w := lineLower multiMax (graph 8 odd)
  have e : (graph 8 multiPM ∩ graph 8 odd).Nonempty := by
    refine ⟨{5,6},mem_inter.mpr ?_⟩
    rw [pairMem (by decide) (by decide),pairMem (by decide) (by decide)]
    exact ⟨.inr (.inr (.inr ⟨rfl,rfl⟩)),rfl,rfl⟩
  have u := (card_pos.mpr e).trans_le w
  change ell (graph 8 multi) (graph 8 odd) + best (graph 8 multi) (nu (graph 8 multi))
    (graph 8 odd) = 4 at q
  rw [← eq]
  change ell (graph 8 multi) (graph 8 odd) = 3
  omega

end Line
end TopEnd
