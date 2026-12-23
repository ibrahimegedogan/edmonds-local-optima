module
public import Bags
public import SmallBudgets
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section
noncomputable section
open Classical Finset
namespace Blossom

variable {V I J : Type} {G : SimpleGraph V} {S : Set V} {P : Partition G S I}
variable {x y : V} {d k : ℕ} {T : SimpleGraph J}

/-- The cut definition used in the minor and bag arguments agrees with Mathlib. -/
theorem branchConnected : Branch G S ↔ (G.induce S).Connected := by
  constructor
  · rintro ⟨⟨a,ha⟩,h⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    let root : S := ⟨a,ha⟩
    let f (v : V) := ∃ hv : v ∈ S, (G.induce S).Reachable root ⟨v,hv⟩
    have step (i) (hi : i ∈ S) (j) (hj : j ∈ S) (e : G.Adj i j) : f i → f j := by
      rintro ⟨_,r⟩
      exact ⟨hj,r.trans (SimpleGraph.Adj.reachable (G := G.induce S) e)⟩
    refine ⟨root,fun v => ?_⟩
    have t := h f (fun i hi j hj e => ⟨step i hi j hj e,step j hj i hi e.symm⟩)
      a ha v v.property
    exact ((t.mp ⟨ha,.rfl⟩).choose_spec)
  intro h
  obtain ⟨v⟩ := h.nonempty
  refine ⟨⟨_,v.property⟩,?_⟩
  intro f edge i hi j hj
  have const {a b : S} (p : (G.induce S).Walk a b) : f a ↔ f b := by
    induction p with
    | nil => rfl
    | @cons a b _ e _ ih => exact (edge a a.property b b.property e).trans ih
  exact const (h.preconnected ⟨i,hi⟩ ⟨j,hj⟩).some

/-- Only vertices of U participate. The last argument bounds bag size. -/
structure TreeBags (G : SimpleGraph V) (U : Set V) (T : SimpleGraph J)
    (B : J → Finset V) (cap : ℕ) : Prop where
  tree : T.IsTree
  inner : ∀ j v, v ∈ B j → v ∈ U
  running : ∀ v ∈ U, (T.induce {j | v ∈ B j}).Connected
  edges : ∀ v ∈ U, ∀ u ∈ U, G.Adj v u → ∃ j, v ∈ B j ∧ u ∈ B j
  size : ∀ j, (B j).card ≤ cap

/-- Only left copies of core vertices survive. Each exterior index survives once. -/
def active (P : Partition G S I) : Set (V ⊕ I) :=
  {z | match z with
       | .inl v => v ∈ S
       | .inr i => ∃ v, v ∈ piece P i}

def link (P : Partition G S I) : V ⊕ I → V ⊕ I → Prop
  | .inl v, .inl u => (inside G S).Adj v u
  | .inl v, .inr i => v ∈ ports G S (piece P i)
  | .inr i, .inl v => v ∈ ports G S (piece P i)
  | .inr _, .inr _ => False

def incidence (P : Partition G S I) : SimpleGraph (V ⊕ I) where
  Adj := link P
  symm := by
    constructor
    rintro (v|i) (u|j) e
    · exact SimpleGraph.Adj.symm (G := inside G S) e
    · exact e
    · exact e
    exact e
  loopless := by
    constructor
    rintro (v|i) e
    · exact (show (inside G S).Adj v v from e).ne rfl
    exact e

theorem leftRadius (P : Partition G S I) (r : Within (inside G S) x y d) :
    Within (incidence P) (.inl x) (.inl y) d := by
  rcases r with rfl|⟨p,h,l⟩
  · exact Or.inl rfl
  let f : V → V ⊕ I := Sum.inl
  have c : ((x :: (p ++ [y])).map f).IsChain (incidence P).Adj :=
    List.isChain_map_of_isChain f (fun _ _ e => e) h.chain
  have t := h.simple.map (show Function.Injective f from Sum.inl_injective)
  exact Or.inr ⟨p.map f,⟨by simpa [f] using t,by simpa [f] using c⟩,by simpa using l⟩

/-- Isolated components can have no contacts. Every other contracted vertex
    is one step from the short-path core or belongs to it. -/
theorem incidenceRadius (P : Partition G (shortCore G x y d) I)
    (path : ∃ p, Path G x y p ∧ p.length % 2 = 0 ∧ p.length+1 ≤ d)
    (z : V ⊕ I) (hz : z ∈ active P) :
    Within (incidence P) (.inl x) z (d+1) ∨ ∀ w, ¬ (incidence P).Adj z w := by
  cases z with
  | inl v =>
    left
    rcases leftRadius P (shortRadius path (i := v) hz) with l|⟨p,t,b⟩
    · exact Or.inl l
    exact Or.inr ⟨_,t,by omega⟩
  | inr i =>
    by_cases l : (ports G (shortCore G x y d) (piece P i)).Nonempty
    · obtain ⟨v,hv⟩ := l
      exact Or.inl ((leftRadius P (shortRadius path hv.1)).step hv)
    right
    rintro (v|j) e
    · exact l ⟨v,e⟩
    exact e

theorem incidenceBags {B : J → Finset (V ⊕ I)}
    (ne : ∀ i, (piece P i).Nonempty)
    (h : TreeBags (incidence P) (active P) T B d) : IncidenceBags P T B d := by
  refine ⟨fun j v e => h.inner j (.inl v) e,
    fun v hv => branchConnected.mpr (h.running (.inl v) hv),
    fun i => branchConnected.mpr (h.running (.inr i) (ne i)),?_,?_,h.size⟩
  · exact fun v hv u hu e => h.edges (.inl v) hv (.inl u) hu
      (show (inside G S).Adj v u from ⟨e,hv,hu⟩)
  exact fun i v hv => h.edges (.inl v) hv.1 (.inr i) (ne i) hv

/-- Complete each table scope to a clique only for decomposition purposes. -/
def torso (P : Partition G S I) : SimpleGraph V where
  Adj v u := (inside G S).Adj v u ∨
    (v ≠ u ∧ ∃ i, v ∈ ports G S (piece P i) ∧ u ∈ ports G S (piece P i))
  symm := by
    constructor
    rintro v u (e|⟨l,i,h,t⟩)
    · exact Or.inl e.symm
    exact Or.inr ⟨l.symm,i,t,h⟩
  loopless := ⟨fun _ e => e.elim (fun l => l.ne rfl) (fun l => l.1 rfl)⟩

theorem torsoBags {B : J → Finset V} (tree : T.IsTree) (h : TableBags P T B d) :
    TreeBags (torso P) S T B d := by
  refine ⟨tree,h.inner,fun v l => branchConnected.mp (h.running v l),?_,h.size⟩
  rintro v hv u hu (e|⟨_,i,l,r⟩)
  · exact h.edges v hv u hu e.1
  obtain ⟨j,q⟩ := h.scope i
  exact ⟨j,q _ l,q _ r⟩

/-- The prescribed decision uses only original edges. The extra clique edges
    certify the layout of the tables and never enter the cost test. -/
theorem prescribedReduction [Fintype V] (free : ¬ Minor33 G) (ne : x ≠ y)
    (k : ℕ) (B : J → Finset (V ⊕ Index G (shortCore G x y (2*k-1)))) :
    let d := 2*k-1
    let S := shortCore G x y d
    let P := components G S
    TreeBags (incidence P) (active P) T B (3*(d+1)+1) →
    TreeBags (torso P) S T (expandBags P B) ((2+F d)*(3*(d+1)+1)) ∧
    (∀ i, ∃ j, ∀ v ∈ ports G S (piece P i), v ∈ expandBags P B j) ∧
    ((∃ M, Near G M x y ∧ (k : ℕ∞) < ell G M x y) ↔
      ∃ N, Feasible P x y N ∧ (k : ℕ∞) < ell (inside G S) N x y) := by
  intro d S P h
  have q := pathCoreBags free B (incidenceBags (fun i => (componentBranch i).1) h)
  exact ⟨torsoBags h.tree q,q.scope,prescribed ne P⟩

end Blossom
