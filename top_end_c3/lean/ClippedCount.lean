module
public import Portion

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {w zt : Finset V → ℚ} {pot : V → ℚ} {r : ℚ}
  {s t : Finset V → ℚ}

variable {C : Edges V}

theorem netCount (d : Dual G X L (pmVec M) pot zt) (m : Match G M) (u : A ⊆ M) :
    (A.card : ℚ) ≤ ∑ e ∈ A, net L pot zt e := by
  have eq := weightCount A M
  rw [inter_eq_left.mpr u] at eq
  rw [← eq]
  exact sum_le_sum fun _ i => netGe d (m.sub (u i))

theorem savedMass (m : PM G (X \ {x,y}) M) (i : x ∈ X) (j : y ∈ X) (n : x ≠ y)
    (l : Reduced X L x) (d : Dual G X L (pmVec M) pot zt) (v : tau X L pot zt ≤ h)
    (ns : ∀ S, ¬Split G M X S) (A : Edges V) :
    (∑ S ∈ L \ A, saving M zt S) ≤ (B₀ h : ℚ)*h +
      ∑ S ∈ deepCuts L M X h \ A, zt S := by
  let D := deepCuts L M X h
  let R := zeroCuts L M \ D
  have a : (∑ S ∈ R, zt S) ≤ (B₀ h : ℚ)*h := by
    calc
      _ ≤ ∑ _ ∈ R, (h : ℚ)/2 := sum_le_sum fun _ q => closedMass d v l ns (mem_sdiff.mp q).1
      _ ≤ (B₀ h : ℚ)*h := by
        rw [sum_const,nsmul_eq_mul]
        have b : (R.card : ℚ) ≤ 2*B₀ h := by exact_mod_cast shallowCount m i j n l d h
        nlinarith [mul_le_mul_of_nonneg_right b (show 0 ≤ (h : ℚ) by positivity)]
  have sub : D \ A ⊆ L \ A := sdiff_subset_sdiff
    ((filter_subset _ _).trans (filter_subset _ _)) (Subset.refl _)
  rw [← sum_sdiff sub]
  apply add_le_add
  · refine le_trans ?_ a
    let T := (L \ A) \ (D \ A)
    have c : T ∩ R ⊆ R := inter_subset_right
    have b := sum_le_sum_of_subset_of_nonneg c (f := zt)
      (fun S p _ => (d.1 S (mem_filter.mp (mem_sdiff.mp p).1).1).2.2)
    apply le_trans _ b
    rw [← filter_mem_eq_inter, sum_filter]
    apply sum_le_sum
    intro S q
    obtain ⟨p,r⟩ := mem_sdiff.mp q
    obtain ⟨u,no⟩ := mem_sdiff.mp p
    have c : S ∉ D := fun k => r (mem_sdiff.mpr ⟨k,no⟩)
    have z := (d.1 S u).2.2
    by_cases eq : boundary M S = ∅
    · have sr : S ∈ R := mem_sdiff.mpr ⟨mem_filter.mpr ⟨u,eq⟩,c⟩
      simp [sr,saving,toll,eq]
    have b : (1 : ℚ) ≤ (boundary M S).card := by
      exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp eq)
    have q : S ∉ R := fun h => eq (mem_filter.mp (mem_sdiff.mp h).1).2
    rw [ite_eq_right q,saving,sub_nonpos]
    exact le_mul_of_one_le_right z b
  apply sum_le_sum
  intro S q
  have eq := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp q).1).1).2
  simp [saving,toll,eq]

theorem clippedCount (m : PM G (X \ {x,y}) M) (i : x ∈ X) (j : y ∈ X) (n : x ≠ y)
    (l : Reduced X L x) (d : Dual G X L (pmVec M) pot zt) (v : tau X L pot zt ≤ h)
    (ns : ∀ S, ¬Split G M X S) (f : PM G X F)
    (atU : ∀ U ∈ C, U ⊆ X ∧ (boundary F U).card = 1 ∧
      ∃ t, AtRim L X U zt t ∧ IsLow L pot zt h X t)
    (dis : ∀ S ∈ C, ∀ T ∈ C, S ≠ T → Disjoint S T) (p : a ∈ X \ verts C)
    (cnt : C.card ≤ 4) (ex : (∑ U ∈ C, (boundary M U).card) ≤ 2*B₀ h)
    (keep : ∀ b ∈ ({x,y} : Finset V), b ∉ verts C → IsLow L pot zt h X (label zt b)) :
    ((M \ removed M C).card : ℚ) ≤ (h : ℚ) + 2*h + 4*h + 2*B₀ h*h + (B₀ h : ℚ)*h +
      ∑ S ∈ deepCuts L M X h \ branchUnion L X C, zt S := by
  have vc : verts C ⊆ X := by
    intro t k
    obtain ⟨U,w,z⟩ := memV.mp k
    exact (atU U w).1 z
  have sub : removed M C ⊆ M := by
    intro e q
    obtain ⟨_,_,r⟩ := mem_biUnion.mp q
    exact (mem_filter.mp r).1
  have lc : branchUnion L X C ⊆ L := by
    intro S q
    obtain ⟨_,_,r⟩ := mem_biUnion.mp q
    exact (mem_filter.mp r).1
  let R := (X \ verts M) \ (verts C \ verts M)
  have res : R ⊆ ({x,y} : Finset V) := by
    unfold R; rw [m.2]; intro u; simp; grind
  have cost : -(2*(h : ℚ)) ≤ ∑ b ∈ R, pot b := by
    calc
      _ ≤ ∑ _ ∈ R, -(h : ℚ) := by
        rw [sum_const,nsmul_eq_mul]
        have b : (R.card : ℚ) ≤ 2 := by exact_mod_cast (card_le_card res).trans_eq (card_pair n)
        nlinarith [mul_le_mul_of_nonneg_right b (show 0 ≤ (h : ℚ) by positivity)]
      _ ≤ _ := by
        apply sum_le_sum
        intro b q
        obtain ⟨k,t⟩ := mem_sdiff.mp q
        exact keptLower d ⟨_,f⟩ (mem_sdiff.mp k).1
          (keep _ (res q) fun j => t (mem_sdiff.mpr ⟨j,(mem_sdiff.mp k).2⟩))
  have mv := m.2.subset.trans sdiff_subset
  have eq := clipIdentity m.1 mv L pot zt
  rw [← sum_sdiff sub,← sum_sdiff (sdiff_subset_sdiff vc (Subset.refl (verts M))),
    ← sum_sdiff lc] at eq
  have a := removeBound l i d m.1 mv f atU dis p cnt ex
  have b := savedMass m i j n l d v ns (branchUnion L X C)
  have c := netCount d m.1 (show M \ removed M C ⊆ M from sdiff_subset)
  unfold R at cost
  linarith only [eq,a,b,c,cost,v]

end C3
