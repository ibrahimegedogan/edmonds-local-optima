module
public import PolytopeDual

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z : V} {h k n : ℕ}


def Laminar (L : Edges V) :=
  ∀ S ∈ L, ∀ T ∈ L, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T

def Reduced (X : Finset V) (L : Edges V) (x : V) :=
  Laminar L ∧ ∀ S ∈ L, x ∉ S ∧ 3 ≤ S.card ∧ 3 ≤ (X \ S).card

def zeroCuts (L W : Edges V) := L.filter fun S => boundary W S = ∅

def Bicritical (G : Edges V) (X : Finset V) :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → HasPM G (X \ {x,y})

variable {L : Edges V} {w zt : Finset V → ℚ} {pot : V → ℚ}

theorem splitSeparates (m : PM G (X \ {x,y}) M) (_i : x ∈ X) (_j : y ∈ X) (r : x ≠ y)
    (s : S ⊆ X) (odd : S.card % 2 = 1) (cl : boundary M S = ∅) : crosses S {x,y} := by
  have c := shoreCount m.1 S
  rw [cl,card_empty,m.2,show (X \ {x,y}) ∩ S = S \ {x,y} by ext; simp; grind] at c
  have h := card_sdiff_add_card_inter S {x,y}
  have b := card_le_card (inter_subset_right : S ∩ {x,y} ⊆ ({x,y} : Finset V))
  rw [card_pair r] at b
  unfold crosses
  rw [inter_comm]
  omega

theorem zeroChain (m : PM G (X \ {x,y}) M) (i : x ∈ X) (j : y ∈ X) (r : x ≠ y)
    (l : Reduced X L x) (odd : ∀ S ∈ L, S ⊆ X ∧ S.card % 2 = 1)
    (S) (p : S ∈ zeroCuts L M) : y ∈ S := by
  obtain ⟨a,b⟩ := mem_filter.mp p
  have c := (pairCross r).mp (splitSeparates m i j r (odd S a).1 (odd S a).2 b)
  exact (c.resolve_left (fun q => (l.2 S a).1 q.1)).1

theorem chainLength (m : PM G (X \ {x,y}) M) (i : x ∈ X) (j : y ∈ X) (r : x ≠ y)
    (l : Reduced X L x) (odd : ∀ S ∈ L, S ⊆ X ∧ S.card % 2 = 1) :
    (zeroCuts L M).card ≤ M.card - 1 := by
  have t := m.1.count
  rw [m.2,card_sdiff_of_subset (by simp [insert_subset_iff,i,j]),card_pair r] at t
  rw [← card_range (M.card-1)]
  apply card_le_card_of_injOn (fun S => (S.card-3)/2)
  · intro S p
    have k := (mem_filter.mp p).1
    obtain ⟨_,a,b⟩ := l.2 S k
    rw [card_sdiff_of_subset (odd S k).1] at b
    apply mem_range.mpr
    change (S.card-3)/2 < M.card-1
    have := (odd S k).2
    omega
  intro S p T q eq
  have u := (mem_filter.mp p).1
  have v := (mem_filter.mp q).1
  have a := (l.2 S u).2.1
  have b := (l.2 T v).2.1
  have c := (odd S u).2
  have d := (odd T v).2
  change (S.card-3)/2 = (T.card-3)/2 at eq
  rcases l.1 S u T v with h|h|h
  · exact eq_of_subset_of_card_le h (by omega)
  · exact (eq_of_subset_of_card_le h (by omega)).symm
  exact (disjoint_left.mp h (zeroChain m i j r l odd S p) (zeroChain m i j r l odd T q)).elim

theorem noSplitLoad (d : Dual G X L w pot zt) (val : tau X L pot zt ≤ 1)
    (l : Reduced X L x) (ns : ∀ S, ¬Split G M X S) :
    ∑ S ∈ L, zt S * (1 - (boundary M S).card : ℚ) ≤ (zeroCuts L M).card * (1/2 : ℚ) := by
  rw [← nsmul_eq_mul,← sum_const]
  unfold zeroCuts
  rw [sum_filter]
  apply sum_le_sum
  intro S p
  obtain ⟨s,o,n⟩ := d.1 S p
  split
  next k =>
    rw [k,card_empty,Nat.cast_zero,sub_zero,mul_one]
    exact le_of_not_gt fun h => ns S ⟨s,o,(l.2 S p).2.1,(l.2 S p).2.2,
      heavyTight d p val h,k⟩
  next k =>
    apply mul_nonpos_of_nonneg_of_nonpos n
    exact sub_nonpos.mpr (by exact_mod_cast
      (Nat.succ_le_of_lt (card_pos.mpr (ne_empty_iff_nonempty.mp k))))

theorem selectedCost (m : PM G (X \ {x,y}) M) (i : x ∈ X) (j : y ∈ X) (r : x ≠ y)
    (d : Dual G X L w pot zt) (paid : ∀ e ∈ M, w e = 1) :
    (M.card : ℚ) ≤ tau X L pot zt - pot x - pot y +
      ∑ S ∈ L, zt S * (1 - (boundary M S).card : ℚ) := by
  have a := slackIdentity m.1 L w zt pot
  have sw : ∑ e ∈ M, w e = (M.card : ℚ) := by
    rw [sum_congr rfl paid]; simp
  have ss : 0 ≤ ∑ e ∈ M, slack L w pot zt e :=
    sum_nonneg fun _ p => (d.2 _ (m.1.sub p)).2
  have eq : ∑ S ∈ L, zt S * (1 - (boundary M S).card : ℚ) =
      -(∑ S ∈ L, zt S * ((boundary M S).card - (1 : ℚ))) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  have b := sum_sdiff (by simp [insert_subset_iff,i,j] : ({x,y} : Finset V) ⊆ X)
    (f := pot)
  rw [sum_insert (by simp [r]),sum_singleton] at b
  rw [sw,m.2,tau] at a
  rw [eq,tau]
  linarith

theorem ordinarySlice (m : PM G (X \ {x,y}) M) (i : x ∈ X) (j : y ∈ X) (r : x ≠ y)
    (d : Dual G X L w pot zt) (paid : ∀ e ∈ M, w e = 1)
    (val : tau X L pot zt ≤ 1) (u : -1 ≤ 2*pot x) (v : -1 ≤ 2*pot y)
    (l : Reduced X L x) (ns : ∀ S, ¬Split G M X S) :
    M.card + 1 ≤ 4 ∧ X.card ≤ 8 := by
  have a := selectedCost m i j r d paid
  have b := noSplitLoad d val l ns
  have c := chainLength m i j r l fun S p => ⟨(d.1 S p).1,(d.1 S p).2.1⟩
  have k := m.1.count
  rw [m.2,card_sdiff_of_subset (by simp [insert_subset_iff,i,j]),card_pair r] at k
  by_cases e : M.card = 0
  · omega
  have t : ((zeroCuts L M).card : ℚ) + 1 ≤ M.card := by
    exact_mod_cast (by omega : (zeroCuts L M).card + 1 ≤ M.card)
  have h : (M.card : ℚ) ≤ 3 := by linarith
  have z : M.card ≤ 3 := by exact_mod_cast h
  omega


theorem bicriticalPotential (big : 4 ≤ X.card) (p : HasPM G X) (bc : Bicritical G X)
    (d : Dual G X L w pot zt) (val : tau X L pot zt ≤ 1) (i : x ∈ X) :
    -1 ≤ 2*pot x := by
  obtain ⟨F,f,h⟩ := p
  obtain ⟨b,a,j⟩ := matePair f (x := x) (by rw [h]; exact i)
  have k : b ∈ X := by rw [← h]; exact memV.mpr ⟨_,j,by simp⟩
  obtain ⟨c,t,n⟩ := exists_mem_ne (by rw [card_erase_of_mem i]; omega :
    1 < (X.erase x).card) b
  obtain ⟨cx,cv⟩ := mem_erase.mp t
  obtain ⟨N,g,q⟩ := bc c cv b k n
  obtain ⟨v,r,u⟩ := matePair g (x := x) (by rw [q]; simp [i,a.1,cx.symm])
  have jv : v ∈ X \ ({c,b} : Finset V) := by rw [← q]; exact memV.mpr ⟨_,u,by simp⟩
  obtain ⟨vv,ve⟩ := mem_sdiff.mp jv
  have bv : b ≠ v := fun h => ve (by simp [h])
  linarith [twoNeighbors d k vv a r bv (bc b k v vv bv),(d.2 _ a.2).1,(d.2 _ r.2).1]

theorem bicriticalSlice (m : PM G (X \ {x,y}) M) (i : x ∈ X) (j : y ∈ X) (r : x ≠ y)
    (p : HasPM G X) (bc : Bicritical G X)
    (d : Dual G X L w pot zt) (paid : ∀ e ∈ M, w e = 1)
    (val : tau X L pot zt ≤ 1) (l : Reduced X L x) (ns : ∀ S, ¬Split G M X S) :
    X.card ≤ 8 := by
  by_cases big : 4 ≤ X.card
  · exact (ordinarySlice m i j r d paid val (bicriticalPotential big p bc d val i)
      (bicriticalPotential big p bc d val j) l ns).2
  omega

theorem markerThreeCharge {t : ℕ} {z : ℚ} (pos : 0 ≤ z) (odd : t % 2 = 1)
    (ex : 0 < z → t ≠ 1) : z * (1 - t + 2) ≤ 0 := by
  rcases pos.eq_or_lt with rfl|p
  · simp
  have a := ex p
  have b : (3 : ℚ) ≤ t := by exact_mod_cast (by omega : 3 ≤ t)
  exact mul_nonpos_of_nonneg_of_nonpos pos (by linarith)

theorem markerTwoCharge {t : ℕ} {z c : ℚ} (pos : 0 ≤ z)
    (nz : t ≠ 0) (ex : 0 < z → t = 1 → c = 0) (half : 2*c ≤ t) :
    z * (1 - t + c) ≤ 0 := by
  rcases pos.eq_or_lt with rfl|p
  · simp
  by_cases e : t = 1
  · simp [ex p e,e]
  have b : (2 : ℚ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
  exact mul_nonpos_of_nonneg_of_nonpos pos (by linarith)

theorem markerBounds (m : ℕ) (cases :
    (m : ℚ) - 1 ≤ 3 ∨ (m : ℚ) - 1 ≤ 5/2 + (m-3 : ℚ)/2 ∨
      (m : ℚ) - 1 ≤ 3 + (m-4 : ℚ)/2) : m ≤ 4 := by
  have h : (m : ℚ) ≤ 4 := by rcases cases with h|h|h <;> linarith
  exact_mod_cast h

end General
