module
public import PathCore

@[expose] public section
noncomputable section
open Classical Finset
namespace Blossom
variable {V : Type} {G : SimpleGraph V}

variable {I : Type} {S : Set V} {x y : V} {M : Reln V} {k : ℕ}

/-- None designates the path core. Distinct exterior pieces have no edges between them. -/
structure Partition (G : SimpleGraph V) (S : Set V) (I : Type) where
  owner : V → Option I
  inner : ∀ v, owner v = none ↔ v ∈ S
  separate : ∀ ⦃v w⦄, G.Adj v w → v ∉ S → w ∉ S → owner v = owner w

def piece (P : Partition G S I) (i : I) := {v | P.owner v = some i}

/-- A row of the Boolean completion table. Selected terminals must match outside. -/
def Table (G : SimpleGraph V) (S K U : Set V) :=
  U ⊆ ports G S K ∧ ∃ N, PM G (K ∪ U) N ∧ ∀ ⦃v w⦄, N v w → v ∈ S → w ∉ S

/-- A vertex has a single label, encoding disjoint terminal selections and
    the unassigned core vertices. The two free ends stay in the core. -/
structure Allocation (P : Partition G S I) (x y : V) where
  label : V → Option I
  outer : ∀ v, v ∉ S → label v = P.owner v
  left : label x = none
  right : label y = none

variable {P : Partition G S I}

def slot (a : Allocation P x y) (i : I) := {v | v ∈ S ∧ a.label v = some i}
def block (a : Allocation P x y) (j : Option I) :=
  {v | v ∈ except x y ∧ a.label v = j}

theorem outside {i : I} {v : V} (h : v ∈ piece P i) : v ∉ S := by
  intro f
  have e : P.owner v = some i := h
  rw [(P.inner _).mpr f] at e
  contradiction

theorem internalBlock (a : Allocation P x y) {v : V} (h : v ∈ block a none) : v ∈ S := by
  by_contra u
  exact u ((P.inner v).mp ((a.outer v u).symm.trans h.2))

theorem externalBlock (a : Allocation P x y) (i : I) :
    block a (some i) = piece P i ∪ slot a i := by
  ext v
  have f (l : a.label v = some i) : v ∈ except x y := by
    have := a.left
    have := a.right
    exact ⟨by grind,by grind⟩
  constructor
  · rintro ⟨_,l⟩
    by_cases t : v ∈ S
    · exact Or.inr ⟨t,l⟩
    exact Or.inl ((a.outer _ t).symm.trans l)
  rintro (h|⟨_,l⟩)
  · have l := (a.outer v (outside h)).trans h
    exact ⟨f l,l⟩
  exact ⟨f l,l⟩

def Feasible (P : Partition G S I) (x y : V) (M : Reln V) :=
  ∃ a : Allocation P x y, PM G (block a none) M ∧
    ∀ i, Table G S (piece P i) (slot a i)

def assign (P : Partition G S I) (M : Reln V) (v : V) :=
  if v ∈ S then if h : v ∈ supp M then P.owner (Classical.choose h) else none
  else P.owner v

theorem assignment (P : Partition G S I) (v : Valid G M) {u w : V} (e : M u w) (l : u ∈ S) :
    assign P M u = P.owner w := by
  have m : u ∈ supp M := ⟨_,e⟩
  unfold assign
  rw [ite_eq_left l,dite_eq_left m,v.uniq (Classical.choose_spec m) e]

theorem project (P : Partition G S I) (h : Near G M x y) (left : x ∈ S) (right : y ∈ S) :
    Feasible P x y (restrict M S) := by
  have lx : x ∉ supp M := fun l => (h.pm.covers x |>.mp l).1 rfl
  have ry : y ∉ supp M := fun l => (h.pm.covers y |>.mp l).2 rfl
  let a : Allocation P x y :=
    ⟨assign P M,fun _ t => ite_eq_right t,by simp [assign,left,lx],by simp [assign,right,ry]⟩
  have aux {u w} (e : M u w) (l : u ∈ S) : a.label u = P.owner w :=
    assignment P h.pm.toValid e l
  have same {u w} (e : M u w) : a.label u = a.label w := by
    by_cases l : u ∈ S <;> by_cases r : w ∈ S
    · rw [aux e l,aux (h.pm.sym e) r,(P.inner _).mpr l,(P.inner _).mpr r]
    · rw [aux e l,a.outer w r]
    · rw [aux (h.pm.sym e) r,a.outer u l]
    rw [a.outer _ l,a.outer _ r,P.separate (h.pm.edge e) l r]
  refine ⟨a,⟨h.pm.toValid.restrictTo _,?_⟩,?_⟩
  · intro u
    constructor
    · rintro ⟨w,e,l,r⟩
      exact ⟨(h.pm.ends e).1,(aux e l).trans ((P.inner _).mpr r)⟩
    intro t
    obtain ⟨w,e⟩ := (h.pm.covers _).mpr t.1
    exact ⟨w,e,internalBlock a t,internalBlock a ⟨(h.pm.ends e).2,(same e).symm.trans t.2⟩⟩
  intro i
  have closed : ∀ ⦃u w⦄, M u w → u ∈ block a (some i) → w ∈ block a (some i) :=
    fun _ _ e t => ⟨(h.pm.ends e).2,(same e).symm.trans t.2⟩
  have q := h.pm.piece closed
  rw [Set.inter_eq_right.mpr (show block a (some i) ⊆ except x y from fun _ t => t.1)] at q
  refine ⟨?_,_,by rw [← externalBlock]; exact q,?_⟩
  · intro u t
    have b : u ∈ block a (some i) := by rw [externalBlock]; exact Or.inr t
    obtain ⟨w,e⟩ := (h.pm.covers _).mpr b.1
    exact ⟨t.1,w,(aux e t.1).symm.trans t.2,h.pm.edge e⟩
  intro u w e l r
  have q0 := (aux e.1 l).trans ((P.inner _).mpr r)
  cases q0.symm.trans e.2.1.2

theorem assemble (ne : x ≠ y) (f : Feasible P x y M) :
    ∃ N, Near G N x y ∧ restrict N S = M := by
  obtain ⟨a,m,t⟩ := f
  let W : Option I → Reln V
    | none => M
    | some i => (t i).2.choose
  have ok (j) : PM G (block a j) (W j) := by
    cases j with
    | none => exact m
    | some i => rw [externalBlock]; exact (t i).2.choose_spec.1
  let N : Reln V := fun u w => ∃ j, W j u w
  have h : Near G N x y := by
    refine ⟨ne,⟨⟨?_,?_,?_⟩,?_⟩⟩
    · rintro _ _ ⟨j,e⟩; exact (ok j).edge e
    · rintro _ _ ⟨j,e⟩; exact ⟨j,(ok j).sym e⟩
    · rintro _ _ _ ⟨i,e⟩ ⟨j,q⟩
      have l := ((ok i).ends e).1.2.symm.trans ((ok j).ends q).1.2
      subst j
      exact (ok i).uniq e q
    intro u
    constructor
    · rintro ⟨w,j,e⟩; exact ((ok j).ends e).1.1
    intro l
    obtain ⟨w,e⟩ := ((ok (a.label u)).covers u).mpr ⟨l,rfl⟩
    exact ⟨w,a.label u,e⟩
  refine ⟨N,h,?_⟩
  funext u w
  apply propext
  constructor
  · rintro ⟨⟨_|i,e⟩,l,r⟩
    · exact e
    exact ((t i).2.choose_spec.2 e l r).elim
  intro e
  exact ⟨⟨none,e⟩,internalBlock a (m.ends e).1,internalBlock a (m.ends e).2⟩

theorem prescribed (ne : x ≠ y) (P : Partition G (shortCore G x y (2*k-1)) I) :
    (∃ M, Near G M x y ∧ (k : ℕ∞) < ell G M x y) ↔
    ∃ N, Feasible P x y N ∧ (k : ℕ∞) < ell (inside G (shortCore G x y (2*k-1))) N x y := by
  constructor
  · rintro ⟨M,h,l⟩
    refine ⟨_,project P h (Or.inl rfl) (Or.inr (Or.inl rfl)),?_⟩
    rw [← not_le,ell_le]
    exact fun s => l.not_ge (ell_le.mpr ((shortTest x y k M G).mpr s))
  rintro ⟨N,f,l⟩
  obtain ⟨M,h,rfl⟩ := assemble ne f
  refine ⟨_,h,?_⟩
  rw [← not_le,ell_le]
  exact fun s => l.not_ge (ell_le.mpr ((shortTest x y k M G).mp s))

/-- Vertices of the complement equivalent under every cut with no crossing edge. -/
def flat (G : SimpleGraph V) (S : Set V) (f : V → Prop) :=
  ∀ v, v ∉ S → ∀ w, w ∉ S → G.Adj v w → (f v ↔ f w)

def classOfVertex (G : SimpleGraph V) (S : Set V) (v : V) :=
  {w | w ∉ S ∧ ∀ f, flat G S f → (f v ↔ f w)}

abbrev Index (G : SimpleGraph V) (S : Set V) :=
  {K : Set V // ∃ v, v ∉ S ∧ classOfVertex G S v = K}

def components (G : SimpleGraph V) (S : Set V) : Partition G S (Index G S) where
  owner v := if h : v ∈ S then none else some ⟨classOfVertex G S v,v,h,rfl⟩
  inner v := by split <;> simp_all
  separate := by
    intro u v g l r
    rw [dite_eq_right l,dite_eq_right r]
    apply congrArg some
    apply Subtype.ext
    change classOfVertex G S u = classOfVertex G S v
    ext w
    exact ⟨fun t => ⟨t.1,fun f h => (h u l v r g).symm.trans (t.2 f h)⟩,
      fun t => ⟨t.1,fun f h => (h u l v r g).trans (t.2 f h)⟩⟩

theorem componentBranch (j : Index G S) : Branch G (piece (components G S) j) := by
  let P := components G S
  obtain ⟨u,l,t⟩ := j.property
  have root : u ∈ piece P j := by
    change (components G S).owner u = some j
    simp only [components,dite_eq_right l]
    exact congrArg some (Subtype.ext t)
  have same {v} (h : v ∈ piece P j) : ∀ f, flat G S f → (f u ↔ f v) := by
    have n := outside h
    change (components G S).owner v = some j at h
    simp only [components,dite_eq_right n,Option.some.injEq] at h
    have eq : classOfVertex G S v = j.val := congrArg Subtype.val h
    have hv : v ∈ classOfVertex G S u := by
      rw [t,← eq]
      exact ⟨n,fun _ _ => Iff.rfl⟩
    exact hv.2
  refine ⟨⟨_,root⟩,?_⟩
  intro f h v hv w hw
  let m := fun z => z ∈ piece P j ∧ f z
  have fm : flat G S m := by
    intro a ha b hb g
    have e : a ∈ piece P j ↔ b ∈ piece P j := by
      change P.owner a = some j ↔ P.owner b = some j
      rw [P.separate g ha hb]
    exact ⟨fun q => ⟨e.mp q.1,(h a q.1 b (e.mp q.1) g).mp q.2⟩,
      fun q => ⟨e.mpr q.1,(h a (e.mpr q.1) b q.1 g).mpr q.2⟩⟩
  have e := (same hv m fm).symm.trans (same hw m fm)
  exact ⟨fun p => (e.mp ⟨hv,p⟩).2,fun p => (e.mpr ⟨hw,p⟩).2⟩

theorem boundedTables [Fintype V] (free : ¬ Minor33 G) (ne : x ≠ y) (k : ℕ) :
    let S := shortCore G x y (2*k-1)
    let P := components G S
    (∀ i, (ports G S (piece P i)).toFinset.card ≤ 2 + F (2*k-1)) ∧
    ((∃ M, Near G M x y ∧ (k : ℕ∞) < ell G M x y) ↔
     ∃ N, Feasible P x y N ∧ (k : ℕ∞) < ell (inside G S) N x y) := by
  intro S P
  refine ⟨fun i => exteriorBound free (componentBranch i) ?_,prescribed ne P⟩
  exact Set.disjoint_left.mpr (fun _ s h => outside h s)

end Blossom
