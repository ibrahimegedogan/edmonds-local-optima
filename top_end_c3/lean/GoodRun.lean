module
public import BrickDual

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {pot : V → ℚ} {zt : Finset V → ℚ} {i j m : ℕ}

def slot (S : Finset V) := (S.card - 3)/2

theorem slotSize (d : Dual G X L (pmVec M) pot zt) (l : Reduced X L x) (sz : X.card = 2*m)
    (q : S ∈ zeroCuts L M) :
    S.card = 2*slot S+3 ∧ slot S ∈ range (m-2) := by
  have a := (mem_filter.mp q).1
  obtain ⟨u,o,_⟩ := d.1 _ a
  obtain ⟨_,b,c⟩ := l.2 _ a
  rw [card_sdiff_of_subset u] at c
  rw [mem_range]
  unfold slot
  omega

theorem slotNested (d : Dual G X L (pmVec M) pot zt) (l : Reduced X L x)
    (p : PM G (X \ {x,y}) M) (a : x ∈ X) (b : y ∈ X) (n : x ≠ y)
    (q : S ∈ zeroCuts L M) (r : T ∈ zeroCuts L M) (h : slot S ≤ slot T) : S ⊆ T := by
  have odd (S) (i : S ∈ L) := And.intro (d.1 _ i).1 (d.1 _ i).2.1
  have u := (mem_filter.mp q).1
  have v := (mem_filter.mp r).1
  have t : S.card ≤ T.card := by
    have := (odd S u).2
    have := (odd T v).2
    have := (l.2 S u).2.1
    have := (l.2 T v).2.1
    unfold slot at h
    omega
  rcases l.1 _ u _ v with j|j|j
  · exact j
  · exact (eq_of_subset_of_card_le j t).symm.subset
  exact (disjoint_left.mp j (zeroChain p a b n l odd _ q) (zeroChain p a b n l odd _ r)).elim

theorem goodCount (b : Brick G X) (d : Dual G X L (pmVec M) pot zt)
    (v : tau X L pot zt ≤ 2) (l : Reduced X L x) (i : x ∈ X) (j : y ∈ X) (ne : x ≠ y)
    (p : PM G (X \ {x,y}) M) (sz : X.card = 2*m) (big : 2 ≤ m) :
    (m-2) + (costly M L pot zt).card ≤ 300 + ((heavyShore L M zt).image slot).card := by
  let C := zeroCuts L M
  let H := heavyShore L M zt
  let B := costly M L pot zt
  have inj : Set.InjOn (@slot V) ↑C := by
    intro S a T g e
    exact Subset.antisymm (slotNested d l p i j ne a g e.le) (slotNested d l p i j ne g a e.ge)
  have inc : H ⊆ C := filter_subset _ _
  have size := card_le_card_of_injOn slot (s := C) (t := range (m-2))
    (fun _ q => (slotSize d l sz q).2) inj
  rw [card_range] at size
  have lo := deficitSum b d v l i j ne p sz big
  have cost : (B.card : ℚ) * (1/100) ≤ ∑ e ∈ M, slack L (pmVec M) pot zt e := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum (s := B) fun _ a => (mem_filter.mp a).2.le).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ h _ => (d.2 _ (p.1.sub h)).2))
  have pay : (∑ S ∈ C, zt S) ≤ H.card + ((C.card : ℚ)-H.card)*(99/100) := by
    have sum : (∑ S ∈ C, zt S) ≤ ∑ S ∈ C, (if S ∈ H then (1:ℚ) else 99/100) := by
      apply sum_le_sum
      intro S a
      split
      · have k := closedMass (h := 2) d (by simpa using v) l (brickNoSplit b M) a
        norm_num at k
        exact k
      next n => exact le_of_not_ge fun g => n (mem_filter.mpr ⟨a,g⟩)
    refine sum.trans ?_
    rw [Finset.sum_ite,filter_mem_eq_inter,inter_eq_right.mpr inc,
      show (C.filter fun x => x ∉ H) = C \ H by ext; simp,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_sdiff_of_subset inc,
      Nat.cast_sub (card_le_card inc)]
    exact le_of_eq (by ring)
  have r : (C.card : ℚ) ≤ ((m-2 : ℕ) : ℚ) := by exact_mod_cast size
  rw [card_image_iff.mpr (inj.mono (fun _ h => inc h))]
  have z : ((m-2 : ℕ) : ℚ) + B.card ≤ 300 + (H.card : ℚ) := by
    unfold C at pay r
    linarith
  exact_mod_cast z

def affected (L M : Edges V) (e : Finset V) :=
  let U := ((zeroCuts L M).filter (e ⊆ ·)).image slot
  if h : U.Nonempty then U.min' h else 0

theorem firstAffected (d : Dual G X L (pmVec M) pot zt) (l : Reduced X L x)
    (p : PM G (X \ {x,y}) M) (a : x ∈ X) (b : y ∈ X) (n : x ≠ y)
    (q : S ∈ zeroCuts L M) (r : T ∈ zeroCuts L M) (h : slot S+1 = slot T) :
    affected L M (T \ S) = slot T := by
  let U := ((zeroCuts L M).filter (T \ S ⊆ ·)).image slot
  have t : slot T ∈ U := mem_image.mpr ⟨_,mem_filter.mpr ⟨r,sdiff_subset⟩,rfl⟩
  have z : U.Nonempty := ⟨_,t⟩
  unfold affected
  dsimp only
  rw [dite_eq_left z]
  apply le_antisymm (min'_le U _ t)
  obtain ⟨Q,u,k⟩ := mem_image.mp (min'_mem U z)
  obtain ⟨a1,a2⟩ := mem_filter.mp u
  by_contra! no
  have sub := slotNested d l p a b n a1 q (by omega)
  have ts : T ⊆ S := by
    intro x i
    by_contra g
    exact g (sub (a2 (mem_sdiff.mpr ⟨i,g⟩)))
  have t1 := card_le_card ts
  unfold slot at h
  omega

theorem fourteen {D : Finset ℕ} (big : 4216 ≤ m) (t : (range (m-2) \ D).card ≤ 300) :
    ∃ r, ∀ i < 14, r+i ∈ D := by
  by_contra! no
  choose j h n using no
  have k := card_le_card_of_injOn (fun x => 14*x+j (14*x)) (s := range 301)
    (t := range (m-2) \ D)
    (fun x i => mem_sdiff.mpr ⟨mem_range.mpr (by dsimp only; have := mem_range.mp i; have := h (14*x); omega),
      n (14*x)⟩) (by
      intro x i y l e
      dsimp only at e
      have := h (14*x)
      have := h (14*y)
      omega)
  rw [card_range] at k
  omega

end C3
