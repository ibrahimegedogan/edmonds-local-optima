module
public import ShortestAug

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
namespace Repair
variable {L R : Type} {G : Graph L R} {M : Edges L R} {k : ℕ}

structure Labels (G : Graph L R) (M : Edges L R) (k : ℕ) where
  left : L → ℕ
  right : R → ℕ
  boundL : ∀ i, left i ≤ k
  boundR : ∀ j, 1 ≤ right j ∧ right j ≤ k+1
  edge : ∀ i j, G i j → right j ≤ left i + 1
  pair : ∀ i j, (i,j) ∈ M → right j = left i
  source : ∀ i, i ∉ rows M → left i = 0
  target : ∀ j, j ∉ cols M → right j = k+1

theorem Labels.sound (b : Labels G M k) (v : Valid G M) : Local G M k := by
  apply local_intro v
  intro n i j l r g
  have u : b.left i ≤ n := by
    clear g l
    induction r with
    | free h => rw [b.source _ h]; omega
    | step _ e p ih =>
      have := b.edge _ _ e
      rw [b.pair _ _ p] at this
      omega
  by_contra f
  have := b.edge _ _ g
  rw [b.target _ f] at this
  omega

theorem capped (G : Graph L R) (M : Edges L R) (k : ℕ) (i : L) :
    ∃ n, n = k ∨ Reach G M n i := ⟨k,Or.inl rfl⟩

def dist (G : Graph L R) (M : Edges L R) (k : ℕ) (i : L) := Nat.find (capped G M k i)

theorem complete (hk : 0 < k) (v : Local G M k) : Nonempty (Labels G M k) := by
  let l := dist G M k
  let r := fun j => if h : j ∈ cols M then l (mem_cols.mp h).choose else k+1
  have eq (i : L) (j : R) (p : (i,j) ∈ M) : r j = l i := by
    dsimp [r]
    rw [dite_eq_left (col p),v.1.right (mem_cols.mp (col p)).choose_spec p]
  have endR (j : R) (h : j ∉ cols M) : r j = k+1 := by dsimp [r]; rw [dite_eq_right h]
  have b (i : L) : l i ≤ k := Nat.find_min' (capped G M k i) (Or.inl rfl)
  have spec (i : L) : l i = k ∨ Reach G M (l i) i := Nat.find_spec (capped G M k i)
  have rb (j : R) : 1 ≤ r j ∧ r j ≤ k+1 := by
    by_cases h : j ∈ cols M
    · obtain ⟨i,p⟩ := mem_cols.mp h
      rw [eq _ _ p]
      have := b i
      by_cases z : l i = 0
      · rcases spec i with q|q
        · omega
        rw [z,reach_zero] at q
        exact (q (row p)).elim
      omega
    rw [endR _ h]; omega
  refine ⟨⟨l,r,b,rb,?_,eq,?_,endR⟩⟩
  · intro i j g
    rcases eq_or_lt_of_le (b i) with h|h
    · rw [h]; exact (rb j).2
    have u := (spec i).resolve_left h.ne
    obtain ⟨z,p,q⟩ := v.cover u g h
    rw [eq _ _ p]
    exact Nat.find_min' (capped G M k z) (Or.inr q)
  · intro i hi
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (capped G M k i) (Or.inr (.free hi)))

theorem characterization (hk : 0 < k) (v : Valid G M) :
    (k : ℕ∞) < ell G M ↔ Nonempty (Labels G M k) := by
  exact ⟨fun h => complete hk (local_iff.mpr ⟨v,h⟩),
    fun ⟨b⟩ => (local_iff.mp (b.sound v)).2⟩

theorem uniqueRow [Fintype L] [Fintype R] (v : Valid G M)
    (bal : Fintype.card L = Fintype.card R) {j : R} (h : freeR M = {j}) :
    ∃! i, i ∉ rows M := by
  have c := v.fc
  rw [h,card_singleton,← bal] at c
  have := v.fr
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (freeL M).card = 1 by omega)
  exact ⟨i,free_l.mp (by simp [hi]),fun u hu => mem_singleton.mp (hi ▸ free_l.mpr hu)⟩

end Repair
end Matching
