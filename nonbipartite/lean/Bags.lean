module
public import Completion

@[expose] public section
noncomputable section
open Classical Finset
namespace Blossom
variable {V : Type} {G : SimpleGraph V}

variable {S : Set V} {I J : Type} {T : SimpleGraph J} {P : Partition G S I}
variable {B : J → Finset (V ⊕ I)} {w : ℕ}

/-- Decomposition conditions on the graph with one vertex per exterior piece.
    T can be any indexing graph, in particular a tree. -/
structure IncidenceBags (P : Partition G S I) (T : SimpleGraph J)
    (B : J → Finset (V ⊕ I)) (w : ℕ) : Prop where
  inner : ∀ j v, Sum.inl v ∈ B j → v ∈ S
  coreBags : ∀ v ∈ S, Branch T {j | Sum.inl v ∈ B j}
  outerBags : ∀ i, Branch T {j | Sum.inr i ∈ B j}
  edges : ∀ v ∈ S, ∀ u ∈ S, G.Adj v u → ∃ j, Sum.inl v ∈ B j ∧ Sum.inl u ∈ B j
  meet : ∀ i, ∀ v ∈ ports G S (piece P i), ∃ j, Sum.inl v ∈ B j ∧ Sum.inr i ∈ B j
  size : ∀ j, (B j).card ≤ w

structure TableBags (P : Partition G S I) (T : SimpleGraph J)
    (A : J → Finset V) (w : ℕ) : Prop where
  inner : ∀ j v, v ∈ A j → v ∈ S
  running : ∀ v ∈ S, Branch T {j | v ∈ A j}
  edges : ∀ v ∈ S, ∀ u ∈ S, G.Adj v u → ∃ j, v ∈ A j ∧ u ∈ A j
  scope : ∀ i, ∃ j, ∀ v ∈ ports G S (piece P i), v ∈ A j
  size : ∀ j, (A j).card ≤ w

variable [Fintype V]

def replaceNode (P : Partition G S I) : V ⊕ I → Finset V
  | .inl v => {v}
  | .inr i => (ports G S (piece P i)).toFinset

def expandBags (P : Partition G S I) (B : J → Finset (V ⊕ I)) (j : J) :=
  (B j).biUnion (replaceNode P)

theorem inExpansion {v : V} {j : J} : v ∈ expandBags P B j ↔
    Sum.inl v ∈ B j ∨ ∃ i, Sum.inr i ∈ B j ∧ v ∈ ports G S (piece P i) := by
  rw [expandBags,mem_biUnion]
  constructor
  · rintro ⟨u|i,h,l⟩
    · have e : v = u := mem_singleton.mp l
      exact Or.inl (e.symm ▸ h)
    exact Or.inr ⟨i,h,Set.mem_toFinset.mp l⟩
  rintro (h|⟨i,h,t⟩)
  · exact ⟨_,h,mem_singleton_self v⟩
  exact ⟨_,h,Set.mem_toFinset.mpr t⟩

theorem runningIntersection (q : IncidenceBags P T B w) (v : V) (h : v ∈ S) :
    Branch T {j | v ∈ expandBags P B j} := by
  obtain ⟨⟨z,hz⟩,c⟩ := q.coreBags v h
  have old {j} (m : Sum.inl v ∈ B j) : v ∈ expandBags P B j := inExpansion.mpr (Or.inl m)
  refine ⟨⟨z,old hz⟩,?_⟩
  intro f flat
  have main := c f (fun _ l _ r => flat _ (old l) _ (old r))
  have root (j) (m : v ∈ expandBags P B j) : f z ↔ f j := by
    rcases inExpansion.mp m with u|⟨i,l,t⟩
    · exact main z hz j u
    obtain ⟨a,b,e⟩ := q.meet i v t
    have added {j} (d : Sum.inr i ∈ B j) : v ∈ expandBags P B j :=
      inExpansion.mpr (Or.inr ⟨i,d,t⟩)
    exact (main z hz a b).trans ((q.outerBags i).2 f
      (fun _ s _ r => flat _ (added s) _ (added r)) a e j l)
  exact fun j l k r => (root j l).symm.trans (root k r)

theorem replaceBags (q : IncidenceBags P T B w) {b : ℕ} (pos : 1 ≤ b)
    (bound : ∀ i, (ports G S (piece P i)).toFinset.card ≤ b) :
    TableBags P T (expandBags P B) (b*w) := by
  refine ⟨?_,runningIntersection q,?_,?_,?_⟩
  · intro j v h
    rcases inExpansion.mp h with l|⟨_,_,r⟩
    · exact q.inner _ _ l
    exact r.1
  · intro v h u l e
    obtain ⟨j,s,r⟩ := q.edges _ h _ l e
    exact ⟨j,inExpansion.mpr (Or.inl s),inExpansion.mpr (Or.inl r)⟩
  · intro i
    obtain ⟨j,s⟩ := (q.outerBags i).1
    exact ⟨j,fun v t => inExpansion.mpr (Or.inr ⟨i,s,t⟩)⟩
  intro j
  rw [Nat.mul_comm]
  refine (card_biUnion_le_card_mul _ _ b ?_).trans (Nat.mul_le_mul_right _ (q.size j))
  rintro (v|i) _
  · simpa only [replaceNode,card_singleton] using pos
  exact bound i

theorem pathCoreBags (free : ¬ Minor33 G) {x y : V} {d : ℕ}
    (B : J → Finset (V ⊕ Index G (shortCore G x y d)))
    (q : IncidenceBags (components G (shortCore G x y d)) T B (3*(d+1)+1)) :
    let P := components G (shortCore G x y d)
    TableBags P T (expandBags P B) ((2+F d)*(3*(d+1)+1)) := by
  apply replaceBags q (by omega)
  exact fun i => exteriorBound free (componentBranch i)
    (Set.disjoint_left.mpr fun _ s h => outside h s)

end Blossom
