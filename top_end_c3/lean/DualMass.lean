module
public import Radius

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

variable {w zt : Finset V → ℚ} {pot : V → ℚ}

theorem weightCount (F M : Edges V) : (∑ e ∈ F, pmVec M e) = ((F ∩ M).card : ℚ) := by
  unfold pmVec
  rw [← sum_filter,filter_mem_eq_inter]
  simp

theorem optimalLaminar (g : Simple G) (v : verts G ⊆ X) (p : HasPM G X) (i : x ∈ X)
    (ok : Score G X M h) :
    ∃ F L y z, PM G X F ∧ Reduced X L x ∧ Dual G X L (pmVec M) y z ∧
      tau X L y z = ∑ e ∈ F, pmVec M e ∧ tau X L y z ≤ h ∧
      (∀ A, PM G X A → (∑ e ∈ A, pmVec M e) ≤ tau X L y z) ∧
      ∀ K u r, Dual G X K (pmVec M) u r → tau X L y z ≤ tau X K u r := by
  have ne : (completions G X).Nonempty := by obtain ⟨_,m⟩ := p; exact ⟨_,memCompletions.mpr m⟩
  let val (A : Edges V) := ∑ e ∈ A, pmVec M e
  obtain ⟨F,j,k⟩ := bestAttain val ne
  have pm := memCompletions.mp j
  have bound (t) (u : Fractional G X (oddFamily X x) t) : valLP G (pmVec M) t ≤ val F := by
    obtain ⟨A,m,r⟩ := integralOfPM g v p i (pmVec M) t u
    rw [k]; exact r.trans (bestUpper val (memCompletions.mpr m))
  obtain ⟨L,y,z,l,d,a⟩ := reducedDual g v p i (fun _ _ => by unfold pmVec; split <;> simp) bound
  have eq := le_antisymm a (pmWeakDual pm d)
  refine ⟨F,L,y,z,pm,l,d,eq,?_,fun _ m => pmWeakDual m d,fun _ _ _ q => a.trans (pmWeakDual pm q)⟩
  rw [eq]
  unfold val
  rw [weightCount]
  exact_mod_cast ok F pm

theorem massTight (d : Dual G X L w pot zt) (i : S ∈ L)
    (val : tau X L pot zt ≤ h) (big : (h : ℚ)/2 < zt S) : Tight G X S := by
  intro M p
  obtain ⟨s,o,_⟩ := d.1 S i
  have a := oddBoundary p s o
  have b := cutCharge d p i
  have n : 0 ≤ ∑ e ∈ M, w e := sum_nonneg fun _ j => (d.2 _ (p.1.sub j)).1
  by_contra u
  have f : (3 : ℚ) ≤ (boundary M S).card := by
    exact_mod_cast (by omega : 3 ≤ (boundary M S).card)
  have := mul_nonneg (d.1 S i).2.2 (sub_nonneg.mpr f)
  nlinarith

theorem tripleLimit (d : Dual G X L w pot zt) (i : S ∈ L) (p : PM G X M)
    (val : tau X L pot zt ≤ 2) (big : 1/2 < zt S) :
    (boundary M S).card = 1 ∨ (boundary M S).card = 3 := by
  obtain ⟨s,o,nn⟩ := d.1 S i
  have a := oddBoundary p s o
  have b := cutCharge d p i
  have n : 0 ≤ ∑ e ∈ M, w e := sum_nonneg fun _ j => (d.2 _ (p.1.sub j)).1
  by_contra u
  have f : (5 : ℚ) ≤ (boundary M S).card := by
    exact_mod_cast (by omega : 5 ≤ (boundary M S).card)
  nlinarith [mul_nonneg nn (sub_nonneg.mpr f)]

theorem exclusiveTriple (d : Dual G X L w pot zt) (i : S ∈ L) (j : T ∈ L) (p : PM G X M)
    (val : tau X L pot zt ≤ 2) (a : 1/2 < zt S) (b : 1/2 < zt T)
    (s : (boundary M S).card = 3) (t : (boundary M T).card = 3) : S = T := by
  by_contra ne
  let f (U : Finset V) := zt U * ((boundary M U).card - (1 : ℚ))
  have nn (U) (k : U ∈ L) : 0 ≤ f U := by
    obtain ⟨u,o,r⟩ := d.1 U k
    have odd := oddBoundary p u o
    exact mul_nonneg r (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ (boundary M U).card)))
  have ub := sum_le_sum_of_subset_of_nonneg
    (show ({S,T} : Edges V) ⊆ L by simp [insert_subset_iff,i,j]) (f := f) (fun U k _ => nn U k)
  rw [sum_insert (by simp [ne]),sum_singleton] at ub
  have r := slackIdentity p.1 L w zt pot
  rw [p.2] at r
  have n : 0 ≤ ∑ e ∈ M, w e := sum_nonneg fun _ j => (d.2 _ (p.1.sub j)).1
  have z : 0 ≤ ∑ e ∈ M, slack L w pot zt e := sum_nonneg fun _ j => (d.2 _ (p.1.sub j)).2
  simp only [f,s,t,Nat.cast_ofNat] at ub
  linarith

theorem unitTriple (d : Dual G X L (pmVec W) pot zt) (i : S ∈ L) (p : PM G X M)
    (val : tau X L pot zt ≤ 2) (a : zt S = 1) (s : (boundary M S).card = 3) :
    M ∩ W = ∅ := by
  have ub := cutCharge d p i
  rw [a,s,weightCount] at ub
  apply card_eq_zero.mp
  have le : ((M ∩ W).card : ℚ) ≤ 0 := by norm_num at ub; linarith
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast le)

end C3
