module
public import WalkExamples
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section
open Finset
namespace Blossom

variable {V : Type} {G : SimpleGraph V} {x y : V} {M : Reln V} {n : ℕ}

def EveryEdge (G : SimpleGraph V) :=
  ∀ a b, G.Adj a b → ∃ P, PM G Set.univ P ∧ P a b

/-- A perfect matching sharing one edge gives an augmentation missing
    both ends of that edge. -/
theorem edgeBound [Fintype V] (h : Near G M x y) (ext : EveryEdge G)
    (order : Fintype.card V = 2*n) (large : 2 ≤ n) : ell G M x y ≤ ↑(n-1) := by
  classical
  obtain ⟨a,ha⟩ : ∃ a, a ∈ except x y := by
    by_contra! no
    have sub : (univ : Finset V) ⊆ {x,y} := by
      intro i _
      by_contra bad
      simp only [mem_insert,mem_singleton,not_or] at bad
      exact no i bad
    have := (card_le_card sub).trans card_le_two
    rw [card_univ] at this
    omega
  obtain ⟨b,e⟩ := (h.pm.covers _).mpr ha
  obtain ⟨P,u,q⟩ := ext a b (h.pm.edge e)
  obtain ⟨p,r,_,avoid⟩ := follow h u
  obtain ⟨⟨ax,ay⟩,⟨bx,by'⟩⟩ := h.pm.ends e
  have ap : a ∉ p := fun l => avoid _ l _ e q
  have bp : b ∉ p := fun l => avoid _ l _ (h.pm.sym e) (u.sym q)
  have d : (a :: b :: x :: (p ++ [y])).Nodup := by
    rw [List.nodup_cons,List.nodup_cons]
    exact ⟨by simp [(h.pm.edge e).ne,ax,ay,ap],by simp [bx,by',bp],r.1.simple⟩
  have size := card_le_univ (a :: b :: x :: (p ++ [y])).toFinset
  rw [List.toFinset_card_of_nodup d] at size
  simp only [List.length_cons,List.length_append] at size
  exact ell_le.mpr ⟨_,r,by omega⟩

theorem smallerOrders [Fintype V] (h : Near G M x y) (ext : EveryEdge G)
    (order : Fintype.card V = 2*n) (large : 2 ≤ n) (small : n < 4) :
    ell G M x y ≤ ↑((n+1)/2) :=
  (edgeBound h ext order large).trans (ENat.natCast_le_natCast.mpr (by omega))

namespace Examples

def first (i : Fin 8) : Fin 8 := ([1,0,4,6,2,7,3,5] : List (Fin 8))[i.val]'i.isLt
def second (i : Fin 8) : Fin 8 := ([4,6,3,2,0,7,1,5] : List (Fin 8))[i.val]'i.isLt
def third (i : Fin 8) : Fin 8 := ([2,6,0,7,5,4,1,3] : List (Fin 8))[i.val]'i.isLt
def holes (i : Fin 8) : Fin 8 := ([1,0,3,2,5,4,6,7] : List (Fin 8))[i.val]'i.isLt

def edge8 (a b : Fin 8) : Bool := decide (first a = b ∨ second a = b ∨ third a = b)

def eight : SimpleGraph (Fin 8) where
  Adj a b := edge8 a b
  symm := by constructor; exact (show ∀ i j, edge8 i j = true → edge8 j i = true by decide)
  loopless := by constructor; exact (show ∀ i, ¬ edge8 i i = true by decide)

theorem pmEight (m : Fin 8 → Fin 8) (inv : ∀ i, m (m i) = i)
    (e : ∀ i, edge8 i (m i) = true) : PM eight Set.univ (pairs m) := by
  have adj (i) : eight.Adj i (m i) := e i
  refine ⟨⟨?_,?_,?_⟩,fun i => ⟨fun _ => Set.mem_univ _,fun _ => ⟨m i,rfl,(adj i).ne⟩⟩⟩
  · rintro i _ ⟨rfl,_⟩; exact adj i
  · rintro i _ ⟨rfl,t⟩; exact ⟨inv i,t.symm⟩
  exact fun _ _ _ l r => l.1.symm.trans r.1

theorem extendEight : EveryEdge eight := by
  intro a b g
  have e : first a = b ∨ second a = b ∨ third a = b := of_decide_eq_true g
  rcases e with t|t|t
  · exact ⟨_,pmEight first (by decide) (by decide),t,g.ne⟩
  · exact ⟨_,pmEight second (by decide) (by decide),t,g.ne⟩
  exact ⟨_,pmEight third (by decide) (by decide),t,g.ne⟩

theorem eightConnected : eight.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  have step : ∀ i : Fin 8, i ≠ 0 → ∃ j, j.val < i.val ∧ edge8 i j = true := by decide
  refine ⟨0,?_⟩
  intro i
  induction i using WellFounded.induction (measure (fun v : Fin 8 => v.val)).wf with
  | h i ih =>
    by_cases z : i = 0
    · subst i; exact .rfl
    obtain ⟨j,l,e⟩ := step i z
    exact (ih j l).trans (show eight.Adj i j from e).symm.reachable

theorem counterexample :
    eight.Connected ∧ EveryEdge eight ∧
    Near eight (pairs holes) 6 7 ∧ ell eight (pairs holes) 6 7 = 3 ∧
    ∀ x y M, Near eight M x y → ell eight M x y ≤ 3 := by
  have h : Near eight (pairs holes) 6 7 :=
    matching (by decide) (by decide) (by decide)
      (show ∀ i, holes i ≠ i → edge8 i (holes i) = true by decide)
  have empty : walks edge8 holes 7 2 6 = [] := by decide
  have adj : ∀ a b, eight.Adj a b ↔ edge8 a b = true := fun _ _ => Iff.rfl
  have cost := certify (k := 2) (p := [1,0,2,3]) adj h
    (by rw [empty]; simp) (by decide) (by decide)
  exact ⟨eightConnected,extendEight,h,cost.1,fun _ _ _ r =>
    edgeBound (n := 4) r extendEight (by decide) (by decide)⟩

end Examples
end Blossom
