module
public import RunLayers

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {pot : V → ℚ} {zt : Finset V → ℚ} {i j m : ℕ}

variable {D : ℕ → Finset V} {r : ℕ}

def level (D : ℕ → Finset V) (x : V) := ((range 14).filter fun i => x ∉ D i).card

theorem levelAt (chain : ∀ i < 14, ∀ j < 14, i ≤ j → D i ⊆ D j) (t : i < 14) :
    level D x ≤ i ↔ x ∈ D i := by
  constructor
  · intro h
    by_contra n
    have a : range (i+1) ⊆ (range 14).filter fun i => x ∉ D i := by
      intro j k
      have := mem_range.mp k
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),fun p => n (chain _ (by omega) i t (by omega) p)⟩
    have := card_le_card a
    rw [card_range] at this
    unfold level at h
    omega
  intro h
  have a : (range 14).filter (fun i => x ∉ D i) ⊆ range i := by
    intro j k
    obtain ⟨a,n⟩ := mem_filter.mp k
    exact mem_range.mpr (lt_of_not_ge fun e => n (chain _ t j (mem_range.mp a) e h))
  exact (card_le_card a).trans_eq (card_range _)

theorem levelEdge (d : Dual G X L (pmVec M) pot zt) (run : RunCuts L M pot zt D r)
    (e : adj G a b) :
    990 * (level D b : ℤ) ≤ 990 * level D a + units pot a + units pot b + 1 := by
  let I := (range 14).filter fun i => a ∉ D i
  let J := (range 14).filter fun i => b ∉ D i
  have inc : (J \ I).image D ⊆ L := by
    intro U q
    obtain ⟨i,j,rfl⟩ := mem_image.mp q
    exact (mem_filter.mp (run i (mem_range.mp (mem_filter.mp (mem_sdiff.mp j).1).1)).1).1
  have hit (U) (q : U ∈ (J \ I).image D) :
      99/100 ≤ if crosses U {a,b} then zt U else 0 := by
    obtain ⟨i,j,rfl⟩ := mem_image.mp q
    obtain ⟨l,n⟩ := mem_sdiff.mp j
    obtain ⟨t,u⟩ := mem_filter.mp l
    have v : a ∈ D i := by by_contra k; exact n (mem_filter.mpr ⟨t,k⟩)
    rw [ite_eq_left ((pairCross e.1).mpr (.inl ⟨v,u⟩))]
    exact (run _ (mem_range.mp t)).2.1
  have inj : Set.InjOn D ↑(J \ I) := by
    intro i h j k t
    have z := (run i (mem_range.mp (mem_filter.mp (mem_sdiff.mp h).1).1)).2.2.1
    have q := (run j (mem_range.mp (mem_filter.mp (mem_sdiff.mp k).1).1)).2.2.1
    rw [t,q] at z
    omega
  have h : ((J \ I).card : ℚ) * (99/100) ≤ loadCut L zt {a,b} := by
    rw [← card_image_iff.mpr inj,← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum hit).trans (sum_le_sum_of_subset_of_nonneg inc ?_)
    intro U q _
    split
    · exact (d.1 _ q).2.2
    exact le_rfl
  have k : (J.card : ℚ) ≤ I.card + (J \ I).card := by
    have := card_sdiff_add_card_inter J I
    have := card_le_card (inter_subset_right : J ∩ I ⊆ I)
    exact_mod_cast (by omega : J.card ≤ I.card + (J \ I).card)
  have z : (990 : ℚ) * J.card < 990 * I.card + (units pot a : ℚ) + units pot b + 2 := by
    have l := Rat.lt_floor_add_one (1000 * pot a)
    have u := Rat.lt_floor_add_one (1000 * pot b)
    push_cast at l u
    unfold units
    linarith [dualEdge d e,(d.2 _ e.2).1]
  have k' : 990 * (J.card : ℤ) < 990 * I.card + units pot a + units pot b + 2 := by exact_mod_cast z
  change 990 * (J.card : ℤ) ≤ 990 * I.card + units pot a + units pot b + 1
  omega

def Regular (G : Edges V) (X : Finset V) (rank : V → ℕ) (cost : V → ℤ)
    (lo hi : ℕ → V) (i : ℕ) :=
  lo i ∈ X ∧ hi i ∈ X ∧ rank (lo i) = i ∧ rank (hi i) = i ∧
    adj G (lo i) (hi i) ∧ cost (lo i) ≤ 505 ∧ cost (hi i) ≤ 1510 ∧
    cost (lo i) + cost (hi i) ≤ 1010 ∧
    ∀ z, rank z = i → z = lo i ∨ z = hi i

def Geometry (G : Edges V) (X : Finset V) (rank : V → ℕ) (cost : V → ℤ)
    (lo hi : ℕ → V) :=
  (∀ u ∈ X, cost u ≤ 2000) ∧
  (∀ u v, adj G u v → 990 * (rank v : ℤ) ≤ 990 * rank u + cost u + cost v + 1) ∧
  ∀ i, 1 ≤ i → i ≤ 13 → Regular G X rank cost lo hi i

end C3
