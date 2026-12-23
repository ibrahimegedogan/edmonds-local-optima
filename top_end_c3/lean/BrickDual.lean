module
public import BrickCuts

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {pot : V → ℚ} {zt : Finset V → ℚ} {i j m : ℕ}

theorem avoidTwo (p : ThreeConnected G X) (s : S ⊆ X) (t : S.card ≤ 2)
    (i : x ∈ X) (n : x ∉ S) : ∃ y ∈ X, y ∉ S ∧ adj G x y := by
  have a : 2 ≤ (X \ S).card := by rw [card_sdiff_of_subset s]; have := p.1; omega
  obtain ⟨y,k,e⟩ := differentNeighbor (p.2 S s t) a (mem_sdiff.mpr ⟨i,n⟩)
  exact ⟨_,(mem_sdiff.mp k).1,(mem_sdiff.mp k).2,e⟩

theorem brickLower (b : Brick G X) (d : Dual G X L (pmVec M) pot zt)
    (v : tau X L pot zt ≤ 2) (i : x ∈ X) (e : adj G x y) :
    pmVec M {x,y} - 2 ≤ 2 * pot x := by
  have j := b.2.1 (memV.mpr ⟨_,e.2,(by simp : y ∈ ({x,y} : Finset V))⟩)
  obtain ⟨z,k,n,f⟩ := avoidTwo b.2.2.2.1 (singleton_subset_iff.mpr j) (by simp) i (by simp [e.1])
  have ne : y ≠ z := fun h => n (mem_singleton.mpr h.symm)
  have a := adjustedDeletion (h := 2) d (by simpa using v) j k ne (b.2.2.2.2 _ j _ k ne) (label zt x)
  rw [adjusted,adjusted,dzSym (s := label zt y),dzSym (s := label zt z),
    dzLabel d e.1,dzLabel d f.1] at a
  norm_num at a
  linarith [dualEdge d e,dualEdge d f,(d.2 _ f.2).1]

theorem brickBounds (b : Brick G X) (d : Dual G X L (pmVec M) pot zt)
    (v : tau X L pot zt ≤ 2) (l : Reduced X L a) (i : x ∈ X) :
    -1 ≤ pot x ∧ pot x ≤ 2 := by
  obtain ⟨y,_,_,e⟩ := avoidTwo b.2.2.2.1 (empty_subset _) (by simp) i (by simp)
  refine ⟨by linarith [brickLower b d v i e,(d.2 _ e.2).1],?_⟩
  by_contra! hi
  let U := X.erase x
  have c : Connected G U := by
    have t := b.2.2.2.1.2 {x} (singleton_subset_iff.mpr i) (by simp)
    rwa [sdiff_singleton_eq_erase] at t
  have val : tau X L pot zt ≤ (2 : ℕ) := by simpa using v
  have neg (u) (j : u ∈ U) : adjusted L pot zt u (label zt x) < 0 := by
    obtain ⟨n,p⟩ := mem_erase.mp j
    have t := adjustedDeletion d val i p (Ne.symm n) (b.2.2.2.2 _ i _ p (Ne.symm n)) (label zt x)
    rw [adjusted,dzSelf] at t
    norm_num at t
    linarith
  have av : Avoids G L zt U (label zt x) := by
    intro u j v k f path
    linarith [neg _ j,neg _ k,adjustedEdge d f path,(d.2 _ f.2).1]
  obtain ⟨S,q,h,_,eq⟩ := labelNode l d i
  have cnt : U.card = X.card - 1 := card_erase_of_mem i
  have big := b.2.2.2.1.1
  have large : 3 ≤ S.card := by
    rcases mem_insert.mp q with rfl|r
    · omega
    exact (l.2 S r).2.1
  have sx : S ⊆ X := (mem_insert.mp q).elim (fun e => e.subset) (fun a => (d.1 S a).1)
  obtain ⟨z,t⟩ := card_pos.mp (by rw [card_erase_of_mem h]; omega : 0 < (S.erase x).card)
  obtain ⟨T,r,_,u⟩ := avoidedNode l d c (by omega) q (avoidsCongr av eq)
    (mem_erase.mpr ⟨(mem_erase.mp t).1,sx (mem_erase.mp t).2⟩) (mem_erase.mp t).2
  have r' := (l.2 _ r).2.2
  rw [card_sdiff_of_subset (d.1 _ r).1] at r'
  have := card_le_card u
  omega

def heavyShore (L M : Edges V) (zt : Finset V → ℚ) :=
  (zeroCuts L M).filter fun S => 99/100 ≤ zt S

def costly (M L : Edges V) (pot : V → ℚ) (zt : Finset V → ℚ) :=
  M.filter fun e => 1/100 < slack L (pmVec M) pot zt e

theorem deficitSum (b : Brick G X) (d : Dual G X L (pmVec M) pot zt)
    (v : tau X L pot zt ≤ 2) (l : Reduced X L x) (i : x ∈ X) (j : y ∈ X) (ne : x ≠ y)
    (p : PM G (X \ {x,y}) M) (sz : X.card = 2*m) (big : 2 ≤ m) :
    ((m-2 : ℕ) : ℚ) - ∑ S ∈ zeroCuts L M, zt S +
      ∑ e ∈ M, slack L (pmVec M) pot zt e ≤ 3 := by
  have eq := slackIdentity p.1 L (pmVec M) zt pot
  rw [weightCount,inter_self,tau,p.2] at eq
  have h : ({x,y} : Finset V) ⊆ X := by simp [insert_subset_iff,i,j]
  have cnt := p.1.count
  rw [p.2,card_sdiff_of_subset h,card_pair ne,sz] at cnt
  have a : ((m-2 : ℕ) : ℚ) + 1 = (M.card : ℚ) := by exact_mod_cast (by omega : m-2+1 = M.card)
  have r : (∑ S ∈ L, zt S * ((boundary M S).card - (1 : ℚ))) ≥
      -∑ S ∈ zeroCuts L M, zt S := by
    rw [zeroCuts,sum_filter,← sum_neg_distrib]
    apply sum_le_sum
    intro S t
    split
    next e => simp [e]
    next n =>
      have o : 1 ≤ ((boundary M S).card : ℚ) := by
        exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp n)
      exact (by simp only [neg_zero]; exact mul_nonneg (d.1 _ t).2.2 (by linarith))
  have t : (∑ z ∈ X \ {x,y}, pot z) + (∑ z ∈ ({x,y} : Finset V), pot z) = ∑ z ∈ X, pot z :=
    sum_sdiff h
  rw [sum_pair ne] at t
  have lo := (brickBounds b d v l i).1
  have low := (brickBounds b d v l j).1
  unfold tau at v
  linarith

end C3
