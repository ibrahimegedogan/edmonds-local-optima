module
public import SimpleRoutes

@[expose] public section
noncomputable section
open Classical Finset
namespace Blossom
variable {V : Type} {G : SimpleGraph V}

abbrev Reln (V : Type) := V → V → Prop
structure Valid (G : SimpleGraph V) (M : Reln V) : Prop where
  edge : ∀ ⦃i j⦄, M i j → G.Adj i j
  sym : ∀ ⦃i j⦄, M i j → M j i
  uniq : ∀ ⦃i j k⦄, M i j → M i k → j = k

def supp (M : Reln V) : Set V := {v | ∃ w, M v w}
structure PM (G : SimpleGraph V) (S : Set V) (M : Reln V) : Prop extends Valid G M where
  covers : ∀ i, i ∈ supp M ↔ i ∈ S

def except (x y : V) : Set V := {i | i ≠ x ∧ i ≠ y}
structure Near (G : SimpleGraph V) (M : Reln V) (x y : V) : Prop where
  ne : x ≠ y
  pm : PM G (except x y) M

def D (G : SimpleGraph V) (y : V) : Set V := {x | ∃ M, Near G M x y}
def A (G : SimpleGraph V) (y : V) : Set V :=
  {a | a ≠ y ∧ a ∉ D G y ∧ ∃ d ∈ D G y, G.Adj d a}
def core (G : SimpleGraph V) (y : V) : Set V := D G y ∪ A G y ∪ {y}
def C (G : SimpleGraph V) (y : V) := (core G y)ᶜ

variable {M N : Reln V} {x y a b c d i j : V} {S T : Set V}

theorem PM.ends (h : PM G S M) (e : M i j) : i ∈ S ∧ j ∈ S :=
  ⟨(h.covers _).mp ⟨_,e⟩,(h.covers _).mp ⟨_,h.sym e⟩⟩

theorem Near.free (h : Near G M x y) : ∀ z, ¬ M x z :=
  fun _ e => (h.pm.ends e).1.1 rfl

theorem Near.exposed (h : Near G M x y) : x ∈ D G y := ⟨_,h⟩

theorem nextCore (h : d ∈ D G y) (e : G.Adj d a) : a ∈ core G y := by
  by_cases u : a = y
  · exact Or.inr u
  by_cases v : a ∈ D G y
  · exact Or.inl (Or.inl v)
  exact Or.inl (Or.inr ⟨u,v,d,h,e⟩)

def restrict (M : Reln V) (S : Set V) : Reln V := fun i j => M i j ∧ i ∈ S ∧ j ∈ S
def join (M N : Reln V) : Reln V := fun i j => M i j ∨ N i j

theorem Valid.restrictTo (h : Valid G M) (S : Set V) : Valid G (restrict M S) :=
  ⟨fun _ _ p => h.edge p.1,fun _ _ p => ⟨h.sym p.1,p.2.2,p.2.1⟩,
    fun _ _ _ p q => h.uniq p.1 q.1⟩

theorem PM.piece (h : PM G S M) (closed : ∀ ⦃i j⦄, M i j → i ∈ T → j ∈ T) :
    PM G (S ∩ T) (restrict M T) := by
  refine ⟨h.toValid.restrictTo T,fun v => ⟨?_,?_⟩⟩
  · rintro ⟨u,e,t,_⟩
    exact ⟨(h.ends e).1,t⟩
  · rintro ⟨s,t⟩
    obtain ⟨u,e⟩ := (h.covers _).mpr s
    exact ⟨u,e,t,closed e t⟩

theorem PM.combine (h : PM G S M) (u : PM G T N) (dj : Disjoint S T) :
    PM G (S ∪ T) (join M N) := by
  refine ⟨⟨fun _ _ p => Or.elim p (fun e => h.edge e) (fun e => u.edge e),
    fun _ _ p => Or.imp (fun e => h.sym e) (fun e => u.sym e) p,?_⟩,?_⟩
  · rintro _ _ _ (p|p) (q|q)
    · exact h.uniq p q
    · exact (Set.disjoint_left.mp dj (h.ends p).1 (u.ends q).1).elim
    · exact (Set.disjoint_left.mp dj (h.ends q).1 (u.ends p).1).elim
    exact u.uniq p q
  intro v
  rw [Set.mem_union,← h.covers,← u.covers]
  simp only [supp,Set.mem_ofPred_eq,join,exists_or]

/-- Replace a-b by x-a, moving the first hole from x to b. -/
def slide (M : Reln V) (x a : V) : Reln V := fun i j =>
  (M i j ∧ i ≠ a ∧ j ≠ a) ∨ (i = x ∧ j = a) ∨ (i = a ∧ j = x)

theorem Near.move (h : Near G M x y) (g : G.Adj x a) (p : M a b) :
    Near G (slide M x a) b y := by
  obtain ⟨⟨ax,ay⟩,⟨bx,by'⟩⟩ := h.pm.ends p
  have ab := (h.pm.edge p).ne
  refine ⟨by',⟨⟨?_,?_,?_⟩,?_⟩⟩
  · rintro i j (⟨e,_,_⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact h.pm.edge e
    · exact g
    exact g.symm
  · rintro i j (⟨e,t,u⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact Or.inl ⟨h.pm.sym e,u,t⟩
    · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · intro i j k l r
    have un := @h.pm.uniq i j k
    have fj := h.free j
    have fk := h.free k
    unfold slide at l r
    grind
  intro i
  constructor
  · rintro ⟨j,⟨e,t,u⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨fun eq => u (h.pm.uniq (eq ▸ e : M b j) (h.pm.sym p)),(h.pm.ends e).1.2⟩
    · exact ⟨Ne.symm bx,h.ne⟩
    exact ⟨ab,ay⟩
  rintro ⟨ib,iy⟩
  by_cases s : i = x
  · exact ⟨a,Or.inr (Or.inl ⟨s,rfl⟩)⟩
  by_cases t : i = a
  · exact ⟨x,Or.inr (Or.inr ⟨t,rfl⟩)⟩
  obtain ⟨j,e⟩ := (h.pm.covers _).mpr ⟨s,iy⟩
  exact ⟨j,Or.inl ⟨e,t,fun q => ib (h.pm.uniq (q ▸ h.pm.sym e : M a i) p)⟩⟩

/-- Among matchings retaining a protected edge, maximize agreement with N.
    If neither end can be a hole, the shifting step cannot remove that edge. -/
theorem keepEdge [Fintype V] (h : Near G M x y) (p : M a c)
    (ha : a ∉ D G y) (hc : c ∉ D G y) (t : Near G N d y) :
    ∃ W, Near G W d y ∧ W a c := by
  let candidates := univ.filter fun r : V × Reln V => Near G r.2 r.1 y ∧ r.2 a c
  let common := fun W : Reln V => univ.filter fun e : V × V => N e.1 e.2 ∧ W e.1 e.2
  obtain ⟨⟨z,W⟩,m,maxi⟩ := exists_max_image candidates (fun r => (common r.2).card)
    ⟨(x,M),mem_filter.mpr ⟨mem_univ _,h,p⟩⟩
  obtain ⟨w,e⟩ : Near G W z y ∧ W a c := (mem_filter.mp m).2
  by_cases zd : z = d
  · subst z; exact ⟨W,w,e⟩
  obtain ⟨u,q⟩ := (t.pm.covers z).mpr ⟨zd,w.ne⟩
  obtain ⟨v,f⟩ := (w.pm.covers u).mpr ⟨(t.pm.edge q).ne.symm,(t.pm.ends q).2.2⟩
  have r := w.move (t.pm.edge q) f
  have au : a ≠ u := fun l => hc (w.pm.uniq (l ▸ e : W u c) f ▸ r.exposed)
  have cu : c ≠ u := fun l => ha (w.pm.uniq (l ▸ w.pm.sym e : W u a) f ▸ r.exposed)
  have best : (common (slide W z u)).card ≤ (common W).card :=
    maxi (v,slide W z u) (mem_filter.mpr ⟨mem_univ _,r,Or.inl ⟨e,au,cu⟩⟩)
  have sub : common W ⊆ common (slide W z u) := by
    rintro ⟨i,j⟩ b
    obtain ⟨n,o⟩ : N i j ∧ W i j := (mem_filter.mp b).2
    have no {i j} (n : N i j) (o : W i j) (l : i = u) : False := by
      subst i
      have eq := t.pm.uniq n (t.pm.sym q)
      exact w.free _ (eq ▸ w.pm.sym o : W z u)
    exact mem_filter.mpr ⟨mem_univ _,n,Or.inl ⟨o,no n o,no (t.pm.sym n) (w.pm.sym o)⟩⟩
  have l : (z,u) ∈ common (slide W z u) :=
    mem_filter.mpr ⟨mem_univ _,q,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  rw [← eq_of_subset_of_card_le sub best] at l
  exact (w.free u (mem_filter.mp l).2.2).elim

theorem separation [Fintype V] (h : Near G M x y) (p : M c a) (hc : c ∈ C G y) :
    a ∈ C G y := by
  have cd : c ∉ D G y := fun t => hc (Or.inl (Or.inl t))
  rintro ((ad|⟨_,ha,d,⟨N,t⟩,g⟩)|ay)
  · exact hc (nextCore ad (h.pm.edge (h.pm.sym p)))
  · obtain ⟨W,w,e⟩ := keepEdge h (h.pm.sym p) ha cd t
    exact cd (w.move g e).exposed
  exact (h.pm.ends p).2.2 ay

theorem coreClosed [Fintype V] (h : Near G M x y) (p : M a c) (ha : a ∈ core G y) :
    c ∈ core G y := by
  by_contra hc
  exact separation h (h.pm.sym p) hc ha

theorem outsidePM [Fintype V] (h : Near G M x y) : PM G (C G y) (restrict M (C G y)) := by
  have e : except x y ∩ C G y = C G y := by
    ext v
    exact ⟨fun z => z.2,fun z => ⟨⟨fun l => z (l ▸ Or.inl (Or.inl h.exposed)),
      fun l => z (Or.inr l)⟩,z⟩⟩
  have u := h.pm.piece (T := C G y) (fun _ _ => separation h)
  rw [e] at u
  exact u

end Blossom
