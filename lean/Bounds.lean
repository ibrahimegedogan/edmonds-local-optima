module
public import MainConstruction
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
variable {L R : Type} [Fintype L] [Fintype R]
variable {G : Graph L R} {M N : Edges L R} {j k d : ℕ}

/- Size of the symmetric difference in terms of the two changes. -/
omit [Fintype L] [Fintype R] in
theorem diff_disjoint_parts (M N : Edges L R) :
    (symDiff M N).card = (M \ N).card + (N \ M).card := by
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 (mem_sdiff.mp a).1

omit [Fintype L] [Fintype R] in
theorem walk_distance (v : Valid G M) :
    ell G M ≤ (k : ℕ∞) ↔ ∃ x y d P, d ≤ k ∧ x ∉ rows M ∧ y ∉ cols M ∧ Walk G M x y d P := by
  rw [ell_le]
  constructor
  · rintro ⟨x,y,d,P,l,f,g,w,_⟩
    exact ⟨x,y,d,P,l,f,g,w⟩
  · rintro ⟨x,y,d,P,l,f,g,w⟩
    exact short_walk v f g w l

theorem private_bound (G : Graph L R) (b : ℕ) (hk : 1 ≤ k) :
    beta (PrivatePath.graph G (k-1)) k ≤ b+(k-1)*Fintype.card L ↔ beta G 1 ≤ b := by
  have h := PrivatePath.identity G 1 (k-1)
  rw [show 1+(k-1)=k by omega] at h
  rw [h]; omega

def tests (L R : Type) [Fintype L] [Fintype R] (a b : ℕ) :=
  (univ : Finset L).powersetCard a ×ˢ (univ : Finset R).powersetCard b

theorem test_count (L R : Type) [Fintype L] [Fintype R] (a b : ℕ) :
    (tests L R a b).card ≤ (Fintype.card L)^a * (Fintype.card R)^b := by
  rw [tests,card_product,card_powersetCard,card_powersetCard,card_univ,card_univ]
  exact Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)

theorem balanced_count (h : HasPerfect G) (a : ℕ) :
    (tests L R a a).card ≤ Fintype.card L ^ (2*a) := by
  have b := test_count L R a a
  rw [← h.size.2,← pow_add,← two_mul] at b
  exact b

theorem general_count (G : Graph L R) (a : ℕ) :
    (tests L R (Fintype.card L - nu G + a) (Fintype.card R - nu G + a)).card ≤
      Colors.total L R ^ (Colors.delta G + 2*a) := by
  obtain ⟨N,v,c⟩ := maximum G
  have := v.fr
  have := v.fc
  have eq : Colors.delta G + 2*a =
      (Fintype.card L - nu G + a) + (Fintype.card R - nu G + a) := by
    unfold Colors.delta Colors.total; omega
  rw [eq,pow_add]
  apply (test_count _ _ _ _).trans
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
    (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)

theorem cutoff {r : ℕ} (v : Surplus G r) (hk : 0 < k) (h : Fintype.card L / k ≤ r) :
    worst G ≤ (k : ℕ∞) := by
  apply v.bound.trans
  apply ENat.natCast_le_natCast.mpr
  have b := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_of_le h)
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < r+1)).mpr
  rw [Nat.succ_eq_add_one] at b
  rw [Nat.succ_mul, Nat.mul_comm k]
  omega

namespace Main
variable {h p s c : ℕ}
theorem constant_exists {α : ℝ} (hk : 3 ≤ k) (_a : 0 < α) (b : α < 1/(k:ℝ)) :
    ∃ c : ℕ, 2 ≤ c ∧ (c:ℝ)*(1-α*k) ≥ 2*α+1 := by
  have pos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have den : 0 < 1-α*k := sub_pos.mpr ((lt_div_iff₀ pos).mp b)
  obtain ⟨c,h⟩ := exists_nat_gt ((2*α+1)/(1-α*k))
  refine ⟨c+2,by omega,?_⟩
  have l := (div_lt_iff₀ den).mp h
  push_cast
  linarith

theorem scaling {α : ℝ} (hh : 1 ≤ h) (hc : 2 ≤ c)
    (choice : (c:ℝ)*(1-α*k) ≥ 2*α+1) :
    α*((2*h+k*(c*h) : ℕ) : ℝ) ≤ ((c*h-1 : ℕ) : ℝ) := by
  have l : 1 ≤ c*h := Nat.mul_pos (by omega) hh
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have m := mul_le_mul_of_nonneg_right choice (by positivity : 0 ≤ (h:ℝ))
  rw [Nat.cast_sub l]
  push_cast
  linarith

theorem scaled_extension (A : Board h) {α : ℝ} (hp : 1 ≤ p) (ph : p ≤ h)
    (hk : 3 ≤ k) (hc : 2 ≤ c) (choice : (c:ℝ)*(1-α*k) ≥ 2*α+1) :
    let hs : 2 ≤ c*h := by
      have g := Nat.mul_le_mul_left c (hp.trans ph)
      omega
    let G := graph A k hp ph hs
    ExtendsThrough G ⌊α * (Fintype.card (Rows h k (c*h)) : ℝ)⌋₊ := by
  intro hs G M v l
  apply (expansion A k hp ph hs).2.2 M v
  apply l.trans
  rw [(order h hk hs).1]
  exact Nat.floor_le_of_le (scaling (hp.trans ph) hc choice)

theorem every_edge (A : Board h) (hp : 1 ≤ p) (ph : p ≤ h) (hs : 2 ≤ s)
    (k : ℕ) (i : Rows h k s) (j : Columns h k s) (e : graph A k hp ph hs i j) :
    ∃ M, Valid (graph A k hp ph hs) M ∧ Perfect M ∧ (i,j) ∈ M := by
  obtain ⟨M,v,c,l⟩ := (expansion A k hp ph hs).2.2 _ (one e)
    (by rw [card_singleton];omega)
  exact ⟨M,v,c,l (mem_singleton_self _)⟩

end Main
end Matching
