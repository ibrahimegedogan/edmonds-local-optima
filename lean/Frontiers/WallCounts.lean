module
public import ShortestAug

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
namespace Wall
variable {L R : Type} [Fintype L] [Fintype R]
variable {G : Graph L R} {M : Edges L R} {s e k i : ℕ}

/-- Growth from an arbitrary round reserves the space needed by all subsequent rounds. -/
theorem reserve (v : Local G M k) (a : Surplus G (s-1))
    (f : M.card < Fintype.card L) (hi : i ≤ k) :
    (reached G M i).card + k*s ≤ (reached G M k).card + i*s := by
  have more (j : ℕ) (l : j < k) :
      (reached G M j).card + s ≤ (reached G M (j+1)).card := by
    have b := v.expand a f l.le
    have c := a _ (card_pos.mp (show 0 < (reached G M j).card by omega))
    have g := v.growth l
    have t := v.1.fr
    omega
  suffices ∀ j, i ≤ j → j ≤ k →
      (reached G M i).card + j*s ≤ (reached G M j).card + i*s from this k hi le_rfl
  intro j h
  induction h with
  | refl => intro; exact le_rfl
  | @step j h ih =>
    intro l
    have := ih (by omega)
    have step := more j l
    rw [← Nat.succ_eq_add_one] at step
    rw [Nat.succ_mul]
    omega

theorem layers (v : Local G M k) (a : Surplus G (s-1)) (w : 0 < s)
    (f : M.card < Fintype.card L) (n : Fintype.card L = k*s+1+e) (hi : i ≤ k) :
    1+i*s ≤ (reached G M i).card ∧ (reached G M i).card ≤ 1+i*s+e := by
  have b := v.expand a f hi
  rw [Nat.sub_add_cancel w] at b
  have := reserve v a f hi
  have := card_le_univ (reached G M k)
  omega

theorem fronts (v : Local G M k) (a : Surplus G (s-1)) (w : 0 < s)
    (f : M.card < Fintype.card L) (n : Fintype.card L = k*s+1+e) (hi : i < k) :
    (i+1)*s ≤ (neighbors G (reached G M i)).card ∧
    (neighbors G (reached G M i)).card ≤ (i+1)*s+e := by
  have b := layers v a w f n hi.le
  have c := a _ (card_pos.mp (show 0 < (reached G M i).card by omega))
  have g := v.growth hi
  have t := v.1.fr
  have u := layers (i := i+1) v a w f n hi
  rw [Nat.succ_mul] at u ⊢
  omega

theorem rowBound (v : Local G M k) (a : Surplus G (s-1)) (w : 0 < s)
    (n : Fintype.card L = k*s+1+e) (hk : 0 < k) {x : L} (h : x ∉ rows M) :
    (neighbors G {x}).card ≤ s+e := by
  have r := v.1.fr
  have p := card_pos.mpr (show (freeL M).Nonempty from ⟨_, free_l.mpr h⟩)
  have b := (fronts v a w (by omega) n hk).2
  have sub : neighbors G {x} ⊆ neighbors G (reached G M 0) := by
    intro j hj
    obtain ⟨u,hu,g⟩ := nb.mp hj
    rw [mem_singleton.mp hu] at g
    exact nb.mpr ⟨_,in_reached.mpr (.free h),g⟩
  simpa using (card_le_card sub).trans b

theorem colBound (v : Local G M k) (a : Surplus G (s-1)) (w : 0 < s)
    (f : M.card < Fintype.card L) (n : Fintype.card L = k*s+1+e)
    (hk : 0 < k) {y : R} (h : y ∉ cols M) :
    (univ.filter fun u => G u y).card ≤ s+e := by
  cases k with
  | zero => omega
  | succ k =>
    have b := layers v a w f n (Nat.le_succ k)
    have dj : Disjoint (reached G M k) (univ.filter fun u => G u y) := by
      exact disjoint_left.mpr fun _ i j =>
        v.2 ((in_reached.mp i).hit v.1 (mem_filter.mp j).2 h)
    have t := card_le_univ (reached G M k ∪ (univ.filter fun u => G u y))
    rw [card_union_of_disjoint dj] at t
    rw [Nat.succ_mul] at n
    omega

theorem deficit (k s d j : ℕ) (hj : j < k) (w : 0 < s) :
    let n := k*s+1+(k*d+j)
    (n-1)/k-1 = s-1+d ∧ n%k = (1+j)%k := by
  dsimp
  have a : k*s+1+(k*d+j)-1 = j + k*(s+d) := by rw [Nat.mul_add]; omega
  have b : k*s+1+(k*d+j) = 1+j + k*(s+d) := by rw [Nat.mul_add]; omega
  constructor
  · rw [a,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hj]
    omega
  · rw [b,Nat.add_mul_mod_self_left]

end Wall
end Matching
