module
public import Radius

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {I : Type} [Fintype I] {E W : I → I → Prop} {p q : I → ℤ}

def cost (p q : I → ℤ) := (∑ i, p i) + ∑ j, q j

def Priced (E W : I → I → Prop) (p q : I → ℤ) :=
  ∀ i j, E i j → (if W i j then (1:ℤ) else 0) ≤ p i + q j

theorem priceNonneg (diag : ∀ i, E i i) (ok : Priced E W p q) : 0 ≤ cost p q := by
  rw [cost,← sum_add_distrib]
  exact sum_nonneg fun i _ => le_trans (by split <;> decide) (ok i i (diag i))

theorem priceMin (diag : ∀ i, E i i) (W : I → I → Prop) :
    ∃ p q, Priced E W p q ∧ ∀ a b, Priced E W a b → cost p q ≤ cost a b := by
  let P (n : ℕ) := ∃ p q, Priced E W p q ∧ cost p q = n
  have ne : ∃ n, P n := by
    have ok : Priced E W (fun _ => 1) (fun _ => 0) := by intro i j _; split <;> simp
    exact ⟨_,_,_,ok,(Int.toNat_of_nonneg (priceNonneg diag ok)).symm⟩
  obtain ⟨p,q,ok,eq⟩ := Nat.find_spec ne
  refine ⟨_,_,ok,fun a b f => ?_⟩
  have := Nat.find_min' ne (show P (cost a b).toNat from
    ⟨_,_,f,(Int.toNat_of_nonneg (priceNonneg diag f)).symm⟩)
  rw [eq]
  have := priceNonneg diag f
  omega

theorem tightAssignment (ok : Priced E W p q)
    (opt : ∀ a b, Priced E W a b → cost p q ≤ cost a b) :
    ∃ f : I → I, Function.Injective f ∧ (∀ i, E i (f i)) ∧
      cost p q = ((univ.filter fun i => W i (f i)).card : ℤ) := by
  let t (i) := univ.filter fun j => E i j ∧
    (if W i j then (1:ℤ) else 0) = p i + q j
  have hall (S : Finset I) : S.card ≤ (S.biUnion t).card := by
    let T := S.biUnion t
    let a (i) := p i - if i ∈ S then 1 else 0
    let b (j) := q j + if j ∈ T then 1 else 0
    have f : Priced E W a b := by
      intro i j e
      have u := ok i j e
      have v (iS : i ∈ S) (eq : (if W i j then (1:ℤ) else 0) = p i + q j) : j ∈ T :=
        mem_biUnion.mpr ⟨_,iS,mem_filter.mpr ⟨mem_univ _,e,eq⟩⟩
      unfold a b
      split_ifs <;> grind
    have z := opt a b f
    simp only [cost,a,b,sum_sub_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
      univ_inter,sum_const,nsmul_eq_mul,mul_one] at z
    change S.card ≤ T.card
    omega
  obtain ⟨f,inj,u⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  have h (i) := (mem_filter.mp (u i)).2
  refine ⟨_,inj,fun i => (h i).1,?_⟩
  let r := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  have eq : ∑ i, q (f i) = ∑ i, q i := Equiv.sum_comp r q
  rw [cost,← eq,← sum_add_distrib]
  simp_rw [fun i => (h i).2.symm]
  rw [← sum_filter]
  simp

theorem pairPrice (sur : surplus E)
    (ok : Priced E W p q) (a b : I) : p a + q b ≤ cost p q := by
  let t (i) := univ.filter fun j => if i = a then j = b else E i j ∧ j ≠ b
  have hall (S : Finset I) : S.card ≤ (S.biUnion t).card := by
    let T := S.erase a
    by_cases ne : T.Nonempty
    · have lt := sur T ne (fun h => notMem_erase a S (show a ∈ T by rw [h]; simp))
      have sub : columns E T ⊆ insert b (S.biUnion t) := by
        intro j u
        obtain ⟨i,v,w⟩ := colMem.mp u
        obtain ⟨d,l⟩ := mem_erase.mp v
        by_cases n : j = b
        · simp [n]
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨_,l,mem_filter.mpr ⟨mem_univ _,by simp [d,w,n]⟩⟩)
      have c := card_le_card sub
      by_cases i : a ∈ S
      · have h : b ∈ S.biUnion t := mem_biUnion.mpr ⟨_,i,by simp [t]⟩
        rw [insert_eq_of_mem h] at c
        have : T.card = S.card - 1 := card_erase_of_mem i
        omega
      rw [show T = S from erase_eq_of_notMem i] at lt c
      have := card_insert_le b (S.biUnion t)
      omega
    have z := not_nonempty_iff_eq_empty.mp ne
    by_cases i : a ∈ S
    · have h : b ∈ S.biUnion t := mem_biUnion.mpr ⟨_,i,by simp [t]⟩
      have : T.card = S.card - 1 := card_erase_of_mem i
      have := card_pos.mpr (show (S.biUnion t).Nonempty from ⟨_,h⟩)
      rw [show T.card = 0 by simp [z]] at *
      omega
    rw [show T = S from erase_eq_of_notMem i] at z
    simp [z]
  obtain ⟨f,inj,v⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let r := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  have eq : ∑ i, q (f i) = ∑ i, q i := Equiv.sum_comp r q
  have fa : f a = b := by simpa [t] using v a
  rw [cost,← eq,← sum_add_distrib,← add_sum_erase _ _ (mem_univ a),fa]
  refine le_add_of_nonneg_right (sum_nonneg fun i l => ?_)
  have hv := (mem_filter.mp (v i)).2
  rw [ite_eq_right (mem_erase.mp l).1] at hv
  have hi := hv.1
  exact le_trans (by split <;> decide) (ok i _ hi)

def Cheap (E W : I → I → Prop) (h : ℕ) :=
  ∀ f : I → I, Function.Injective f → (∀ i, E i (f i)) →
    (univ.filter fun i => W i (f i)).card ≤ h

theorem coverage {J : Type} [Fintype J] {h k : ℕ} (diag : ∀ i, E i i) (sur : surplus E)
    (cheap : Cheap E W h) (R : Finset I) (dummy : ∀ i ∉ R, ∀ j, E i j)
    (a b : J → I) (ra : ∀ t, a t ∈ R) (ia : Function.Injective a) (ib : Function.Injective b)
    (mark : ∀ t, W (a t) (b t)) (sub : ∀ i j, W i j → E i j)
    (miss : R.card ≤ Fintype.card J + k) : Fintype.card J ≤ (k+1)*h := by
  obtain ⟨p,q,ok,opt⟩ := priceMin diag W
  obtain ⟨f,inj,fe,eq⟩ := tightAssignment ok opt
  have ub : cost p q ≤ h := by rw [eq]; exact_mod_cast cheap f inj fe
  by_cases ne : (univ : Finset I).Nonempty
  case neg =>
    have z : (univ : Finset J) = ∅ := eq_empty_of_forall_notMem fun i _ => ne ⟨a i,mem_univ _⟩
    rw [← card_univ,z,card_empty]; omega
  obtain ⟨m,_,lo⟩ := exists_min_image univ q ne
  let u i := p i + q m
  let v j := q j - q m
  have z (i j) (e : E i j) : 0 ≤ p i + q j :=
    le_trans (by split <;> decide) (ok i j e)
  have hn (i) : -(h : ℤ) ≤ u i := by
    have := z m m (diag m)
    have := z i i (diag i)
    have := (pairPrice sur ok m i).trans ub
    unfold u; omega
  have vn (j) : 0 ≤ v j := sub_nonneg.mpr (lo j (mem_univ j))
  let A := univ.image a
  have sa : A ⊆ R := image_subset_iff.mpr fun i _ => ra i
  have s1 : -(↑k * (h : ℤ)) ≤ ∑ i ∈ univ \ A, u i := by
    have r : (R \ A).card ≤ k := by
      rw [card_sdiff_of_subset sa,show A.card = Fintype.card J by
        rw [show A = _ from rfl,card_image_of_injective _ ia,card_univ]]
      omega
    have l := sum_le_sum (s := R \ A) (fun i _ => hn i)
    rw [sum_const,nsmul_eq_mul,mul_neg] at l
    have t : ((R \ A).card : ℤ) * h ≤ ↑k * (h:ℤ) := by exact_mod_cast Nat.mul_le_mul_right h r
    refine (neg_le_neg t).trans (l.trans ?_)
    apply sum_le_sum_of_subset_of_nonneg (fun i j =>
      mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp j).2⟩)
    intro i j n
    exact z _ _ (dummy i (fun r => n (mem_sdiff.mpr ⟨r,(mem_sdiff.mp j).2⟩)) m)
  have s2 : (∑ i, v (b i)) ≤ ∑ j, v j := by
    rw [← sum_image ib.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => vn j
  have s3 : (Fintype.card J : ℤ) ≤ (∑ i ∈ A, u i) + ∑ i, v (b i) := by
    rw [show A = univ.image a from rfl,sum_image ia.injOn,← sum_add_distrib]
    have one (i : J) (_ : i ∈ univ) : (1 : ℤ) ≤ u (a i) + v (b i) := by
      have r := ok _ _ (sub _ _ (mark i))
      rw [ite_eq_left (mark i)] at r
      unfold u v; omega
    simpa using sum_le_sum one
  have eq' : (∑ i, u i) + (∑ j, v j) = cost p q := by
    simp only [cost,u,v,sum_add_distrib,sum_sub_distrib]; omega
  have := sum_sdiff (f := u) (subset_univ A)
  rw [Nat.add_mul,one_mul]
  have ans : (Fintype.card J : ℤ) ≤ ↑k * (h:ℤ) + h := by omega
  exact_mod_cast ans

end C3
