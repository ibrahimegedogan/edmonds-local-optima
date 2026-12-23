module
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
noncomputable section
open Classical Finset
namespace Blossom

variable {V : Type} {G : SimpleGraph V} {a b c : V} {p q : List V}

/-- The list contains just the interior vertices, in order. Length in edges is p.length + 1. -/
structure Path (G : SimpleGraph V) (a b : V) (p : List V) : Prop where
  simple : (a :: (p ++ [b])).Nodup
  chain : (a :: (p ++ [b])).IsChain G.Adj

theorem Path.ends (h : Path G a b p) : a ≠ b ∧ a ∉ p ∧ b ∉ p := by
  have s := h.simple
  simp [List.nodup_append] at s
  grind

theorem Path.turn (h : Path G a b p) : Path G b a p.reverse := by
  have s := List.nodup_reverse.mpr h.simple
  have t : (a :: (p ++ [b])).reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (h.chain.imp (fun _ _ e => e.symm))
  simp only [List.reverse_cons,List.reverse_append,List.reverse_nil,List.nil_append,
    List.cons_append] at s t
  exact ⟨s,t⟩

theorem Path.cut (h : Path G a b (p ++ c :: q)) :
    Path G a c p ∧ Path G c b q := by
  have s : ((a :: (p ++ [c])) ++ (q ++ [b])).Nodup := by
    simpa only [List.cons_append,List.append_assoc,List.nil_append] using h.simple
  have t : ((a :: p) ++ (c :: (q ++ [b]))).Nodup := by
    simpa only [List.cons_append,List.append_assoc] using h.simple
  have u := h.chain
  rw [List.append_assoc,List.cons_append,List.isChain_cons_split] at u
  exact ⟨⟨s.of_append_left,u.1⟩,⟨t.of_append_right,u.2⟩⟩

theorem Path.first (h : Path G a b p) (ne : p ≠ []) :
    ∃ v ∈ p, G.Adj a v := by
  cases p with
  | nil => contradiction
  | cons i p => exact ⟨i,by simp,(List.isChain_cons_cons.mp h.chain).1⟩

theorem Path.last (h : Path G a b p) (ne : p ≠ []) :
    ∃ v ∈ p, G.Adj b v := by
  simpa using h.turn.first (by simpa using ne)

end Blossom
