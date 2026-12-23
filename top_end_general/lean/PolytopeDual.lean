module
public import Barriers
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z : V} {h k n : ℕ}


variable {I J : Type} [Fintype I]

theorem scalarFM (L : Finset J) (a b : J → ℚ)
    (h0 : ∀ i ∈ L, a i = 0 → 0 ≤ b i)
    (hp : ∀ i ∈ L, ∀ j ∈ L, 0 < a i → a j < 0 → 0 ≤ a i*b j - a j*b i) :
    ∃ t : ℚ, ∀ i ∈ L, 0 ≤ b i + t * a i := by
  let r (i) := -b i / a i
  by_cases pl : (L.filter fun i => 0 < a i).Nonempty
  · obtain ⟨k,q,u⟩ := exists_max_image _ r pl
    obtain ⟨kl,ka⟩ := mem_filter.mp q
    refine ⟨r k,?_⟩
    intro i l
    rcases lt_trichotomy (a i) 0 with d|d|d
    · have h := hp k kl i l ka d
      have t : r k ≤ -b i / a i := by
        rw [le_div_iff_of_neg d]
        unfold r
        rw [div_mul_eq_mul_div,le_div_iff₀ ka]
        linarith
      have := (le_div_iff_of_neg d).mp t
      linarith
    · simpa [d] using h0 i l d
    have := (div_le_iff₀ d).mp (u i (mem_filter.mpr ⟨l,d⟩))
    linarith
  by_cases nl : (L.filter fun i => a i < 0).Nonempty
  · obtain ⟨k,_,u⟩ := exists_min_image _ r nl
    refine ⟨r k,?_⟩
    intro i l
    rcases lt_trichotomy (a i) 0 with d|d|d
    · have := (le_div_iff_of_neg d).mp (u i (mem_filter.mpr ⟨l,d⟩))
      linarith
    · simpa [d] using h0 i l d
    exact (pl ⟨i,mem_filter.mpr ⟨l,d⟩⟩).elim
  refine ⟨0,?_⟩
  intro i l
  have d := le_antisymm (le_of_not_gt (fun h => pl ⟨i,mem_filter.mpr ⟨l,h⟩⟩))
    (le_of_not_gt (fun h => nl ⟨i,mem_filter.mpr ⟨l,h⟩⟩))
  simpa using h0 i l d


def lin (u b : I → ℚ) : ℚ := ∑ i, u i * b i

def eliminate (a : I → ℚ) (p : (I → ℚ) × (I → ℚ)) :=
  fun i => lin p.1 a * p.2 i - lin p.2 a * p.1 i

theorem linEliminate (a b u v : I → ℚ) :
    lin (eliminate a (u,v)) b = lin u a * lin v b - lin v a * lin u b := by
  simp only [lin,eliminate,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]

theorem linStep (u b a : I → ℚ) (t : ℚ) :
    lin u (fun i => b i + t*a i) = lin u b + t*lin u a := by
  simp only [lin,mul_add,sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl (fun i _ => by ring)

theorem linSum (u b : I → ℚ) (s : Finset J) (a : J → I → ℚ) (x : J → ℚ) :
    lin u (fun i => b i + ∑ j ∈ s, x j * a j i) =
    lin u b + ∑ j ∈ s, x j * lin u (a j) := by
  simp only [lin,mul_add,sum_add_distrib,mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => by ring))

theorem fmProjection (s : Finset J) (a : J → I → ℚ) :
    ∃ L : Finset (I → ℚ),
      (∀ u ∈ L, (∀ i, 0 ≤ u i) ∧ ∀ j ∈ s, lin u (a j) = 0) ∧
      ∀ b : I → ℚ, (∀ u ∈ L, 0 ≤ lin u b) →
        ∃ x : J → ℚ, ∀ i, 0 ≤ b i + ∑ j ∈ s, x j * a j i := by
  induction s using Finset.induction_on with
  | empty =>
    let e (i : I) := fun j => if i = j then (1 : ℚ) else 0
    refine ⟨univ.image e,?_,?_⟩
    · intro u l
      obtain ⟨i,_,rfl⟩ := mem_image.mp l
      simp [e]
      intro j; split <;> simp
    intro b h
    refine ⟨fun _ => 0,?_⟩
    intro i
    simpa [lin,e] using h _ (mem_image_of_mem e (mem_univ i))
  | @insert j s ne ih =>
    obtain ⟨L,p,q⟩ := ih
    let Z := L.filter fun u => lin u (a j) = 0
    let P := L.filter fun u => 0 < lin u (a j)
    let N := L.filter fun u => lin u (a j) < 0
    let C := (P ×ˢ N).image (eliminate (a j))
    refine ⟨Z ∪ C,?_,?_⟩
    · intro w l
      rcases mem_union.mp l with d|d
      · obtain ⟨t,v⟩ := mem_filter.mp d
        refine ⟨(p w t).1,?_⟩
        intro k i
        rcases mem_insert.mp i with rfl|r
        · exact v
        exact (p w t).2 k r
      obtain ⟨⟨u,v⟩,r,rfl⟩ := mem_image.mp d
      obtain ⟨hp,hn⟩ := mem_product.mp r
      obtain ⟨ul,up⟩ := mem_filter.mp hp
      obtain ⟨vl,vn⟩ := mem_filter.mp hn
      refine ⟨fun i => sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg vn.le
        ((p _ ul).1 i)).trans (mul_nonneg up.le ((p _ vl).1 i))),?_⟩
      intro k i
      rw [linEliminate]
      rcases mem_insert.mp i with rfl|r
      · ring
      rw [(p u ul).2 k r,(p v vl).2 k r]
      ring
    intro b h
    obtain ⟨t,ht⟩ := scalarFM L (fun u => lin u (a j)) (fun u => lin u b)
      (fun u i v => h u (mem_union_left _ (mem_filter.mpr ⟨i,v⟩))) (fun u i v k pu nv => by
        rw [← linEliminate]
        exact h _ (mem_union_right _ (mem_image_of_mem _ (mem_product.mpr
          ⟨mem_filter.mpr ⟨i,pu⟩,mem_filter.mpr ⟨k,nv⟩⟩))))
    obtain ⟨x,hx⟩ := q (fun i => b i + t * a j i) (fun u i => by rw [linStep]; exact ht u i)
    refine ⟨fun k => if k = j then t else x k,?_⟩
    intro i
    simp only [sum_insert ne,ite_true,← add_assoc]
    have eq : (∑ k ∈ s, (if k = j then t else x k) * a k i) = ∑ k ∈ s, x k * a k i :=
      sum_congr rfl fun k l => by rw [ite_eq_right (show k ≠ j from fun e => ne (e ▸ l))]
    rw [eq]
    exact hx i


theorem rationalFarkas (s : Finset J) (a : J → I → ℚ) (b : I → ℚ) :
    (∃ x : J → ℚ, ∀ i, 0 ≤ b i + ∑ j ∈ s, x j * a j i) ↔
    ∀ u : I → ℚ, (∀ i, 0 ≤ u i) → (∀ j ∈ s, lin u (a j) = 0) → 0 ≤ lin u b := by
  obtain ⟨L,p,q⟩ := fmProjection s a
  constructor
  · rintro ⟨x,h⟩ u n d
    have g : 0 ≤ lin u (fun i => b i + ∑ j ∈ s, x j * a j i) :=
      sum_nonneg (fun i _ => mul_nonneg (n i) (h i))
    rw [linSum,sum_eq_zero (fun j l => by rw [d j l,mul_zero]),add_zero] at g
    exact g
  exact fun h => q b (fun u l => h u (p u l).1 (p u l).2)

def feasible (s : Finset J) (a : J → I → ℚ) (b : I → ℚ) (x : J → ℚ) :=
  ∀ i, 0 ≤ b i + ∑ j ∈ s, x j * a j i

def valLP (s : Finset J) (c x : J → ℚ) := ∑ j ∈ s, x j * c j

theorem weakDuality {s : Finset J} {a : J → I → ℚ} {b u : I → ℚ} {c x : J → ℚ}
    (f : feasible s a b x) (n : ∀ i, 0 ≤ u i) (e : ∀ j ∈ s, lin u (a j) + c j = 0) :
    valLP s c x ≤ lin u b := by
  have g : 0 ≤ lin u (fun i => b i + ∑ j ∈ s, x j * a j i) :=
    sum_nonneg (fun i _ => mul_nonneg (n i) (f i))
  rw [linSum,sum_congr rfl (show ∀ j ∈ s, x j * lin u (a j) = -(x j * c j) by
    intro j l; rw [eq_neg_of_add_eq_zero_left (e j l),mul_neg]),sum_neg_distrib] at g
  unfold valLP
  linarith

def extendRow (t : ℚ) (b : I → ℚ) : Option I → ℚ := fun i => i.elim t b
def tailRow (u : Option I → ℚ) : I → ℚ := fun i => u (some i)

theorem linExtend (u : Option I → ℚ) (b : I → ℚ) (t : ℚ) :
    lin u (extendRow t b) = u none * t + lin (tailRow u) b := by
  unfold lin
  rw [Fintype.sum_option]
  rfl

theorem linDiv (u b : I → ℚ) (t : ℚ) :
    lin (fun i => u i / t) b = lin u b / t := by
  unfold lin
  simp only [div_eq_mul_inv,sum_mul]
  exact sum_congr rfl (fun _ _ => by ring)

theorem rationalDuality (s : Finset J) (a : J → I → ℚ) (b : I → ℚ) (c : J → ℚ)
    (nonempty : ∃ x, feasible s a b x)
    (bounded : ∃ B, ∀ x, feasible s a b x → valLP s c x ≤ B) :
    ∃ x u, feasible s a b x ∧ (∀ i, 0 ≤ u i) ∧
      (∀ j ∈ s, lin u (a j) + c j = 0) ∧ valLP s c x = lin u b := by
  obtain ⟨x₀,f₀⟩ := nonempty
  obtain ⟨B,bd⟩ := bounded
  let A := fun j => extendRow (c j) (a j)
  obtain ⟨L,p,q⟩ := fmProjection s A
  have solve (t : ℚ) (h : ∀ u ∈ L, 0 < u none → t ≤ lin (tailRow u) b / u none) :
      ∃ x, feasible s a b x ∧ t ≤ valLP s c x := by
    have w (u) (l : u ∈ L) : 0 ≤ lin u (extendRow (-t) b) := by
      rw [linExtend]
      rcases ((p u l).1 none).eq_or_lt with d|d
      · have n (i) : 0 ≤ tailRow u i := (p u l).1 _
        have z (j) (k : j ∈ s) : lin (tailRow u) (a j) = 0 := by
          have e := (p u l).2 j k
          unfold A at e
          rw [linExtend,← d,zero_mul,zero_add] at e
          exact e
        rw [← d,zero_mul,zero_add]
        exact (rationalFarkas s a b).mp ⟨_,f₀⟩ _ n z
      have := (le_div_iff₀ d).mp (h u l d)
      linarith
    obtain ⟨x,hx⟩ := q _ w
    have z : 0 ≤ -t + valLP s c x := hx none
    exact ⟨x,fun i => hx (some i),by linarith⟩
  let P := L.filter fun u => 0 < u none
  have ne : P.Nonempty := by
    by_contra h
    obtain ⟨x,f,r⟩ := solve (B+1) (fun u l d => (h ⟨u,mem_filter.mpr ⟨l,d⟩⟩).elim)
    linarith [bd x f]
  obtain ⟨u,i,r⟩ := exists_min_image P (fun u => lin (tailRow u) b / u none) ne
  obtain ⟨l,d⟩ := mem_filter.mp i
  obtain ⟨x,f,w⟩ := solve _ (fun v j t => r v (mem_filter.mpr ⟨j,t⟩))
  let y := fun i => tailRow u i / u none
  have n (i) : 0 ≤ y i := div_nonneg ((p u l).1 _) d.le
  have eq (j) (k : j ∈ s) : lin y (a j) + c j = 0 := by
    have z := (p u l).2 j k
    unfold A at z
    rw [linExtend] at z
    unfold y
    rw [linDiv,← eq_neg_iff_add_eq_zero,div_eq_iff d.ne']
    linarith
  exact ⟨x,y,f,n,eq,le_antisymm (weakDuality f n eq) (by unfold y; rw [linDiv]; exact w)⟩


def crosses (S e : Finset V) := (e ∩ S).card = 1
def boundary (M : Edges V) (S : Finset V) := M.filter (crosses S)

theorem pairCross (d : x ≠ y) :
    crosses S {x,y} ↔ (x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S) := by
  unfold crosses
  by_cases p : x ∈ S <;> by_cases q : y ∈ S
  · rw [inter_eq_left.mpr (by simp [insert_subset_iff,p,q]),card_pair d]
    simp [p,q]
  · rw [show ({x,y} : Finset V) ∩ S = {x} by ext; simp; grind]
    simp [p,q]
  · rw [show ({x,y} : Finset V) ∩ S = {y} by ext; simp; grind]
    simp [p,q]
  rw [show ({x,y} : Finset V) ∩ S = ∅ by ext; simp; grind]
  simp [p,q]

theorem verticesSum {R : Type} [AddCommMonoid R] (m : Match G M) (y : V → R) :
    ∑ e ∈ M, ∑ i ∈ e, y i = ∑ i ∈ verts M, y i := by
  have d : (↑M : Set (Finset V)).PairwiseDisjoint id :=
    fun _ p _ q n => disjoint_left.mpr fun _ u v => n (m.uniq p q u v)
  exact (sum_biUnion d).symm

theorem shoreCount (m : Match G M) (S : Finset V) :
    (verts M ∩ S).card = 2*(inside M S).card + (boundary M S).card := by
  have a := verticesSum m (fun x => if x ∈ S then 1 else (0 : ℕ))
  simp only [← sum_filter,filter_mem_eq_inter,sum_const_nat (m := 1) (fun _ _ => rfl),
    Nat.mul_one] at a
  rw [← a]
  have c (e) (i : e ∈ M) : (e ∩ S).card =
      2*(if e ⊆ S then 1 else 0) + (if crosses S e then 1 else 0) := by
    unfold crosses
    by_cases h : e ⊆ S
    · simp [h,m.two _ i]
    have d : (e ∩ S).card < 2 := by
      rw [← m.two e i]
      exact card_lt_card ⟨inter_subset_left,fun l => h (l.trans inter_subset_right)⟩
    rw [ite_eq_right h]
    split <;> omega
  rw [sum_congr rfl c,sum_add_distrib,← mul_sum,← sum_filter,← sum_filter]
  simp [inside,boundary]

theorem oddBoundary (m : PM G X M) (p : S ⊆ X) (o : S.card % 2 = 1) :
    (boundary M S).card % 2 = 1 := by
  have h := shoreCount m.1 S
  rw [m.2,inter_eq_right.mpr p] at h
  omega

def Tight (G : Edges V) (X S : Finset V) :=
  ∀ M, PM G X M → (boundary M S).card = 1

def Split (G W : Edges V) (X S : Finset V) :=
  S ⊆ X ∧ S.card % 2 = 1 ∧ 3 ≤ S.card ∧ 3 ≤ (X \ S).card ∧
    Tight G X S ∧ boundary W S = ∅

def loadCut (L : Edges V) (z : Finset V → ℚ) (e : Finset V) :=
  ∑ S ∈ L, if crosses S e then z S else 0

def slack (L : Edges V) (w : Finset V → ℚ) (y : V → ℚ) (z : Finset V → ℚ)
    (e : Finset V) := (∑ i ∈ e, y i) - loadCut L z e - w e

def tau (X : Finset V) (L : Edges V) (y : V → ℚ) (z : Finset V → ℚ) :=
  (∑ i ∈ X, y i) - ∑ S ∈ L, z S

def Dual (G : Edges V) (X : Finset V) (L : Edges V) (w : Finset V → ℚ)
    (y : V → ℚ) (z : Finset V → ℚ) :=
  (∀ S ∈ L, S ⊆ X ∧ S.card % 2 = 1 ∧ 0 ≤ z S) ∧
    ∀ e ∈ G, 0 ≤ w e ∧ 0 ≤ slack L w y z e

variable {L : Edges V} {w zt : Finset V → ℚ} {pot : V → ℚ}

theorem totalLoad (M L : Edges V) (zt : Finset V → ℚ) :
    ∑ e ∈ M, loadCut L zt e = ∑ S ∈ L, zt S * (boundary M S).card := by
  unfold loadCut
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem slackIdentity (m : Match G M) (L : Edges V) (w zt : Finset V → ℚ) (pot : V → ℚ) :
    tau (verts M) L pot zt - (∑ e ∈ M, w e) =
      (∑ e ∈ M, slack L w pot zt e) +
      ∑ S ∈ L, zt S * ((boundary M S).card - (1 : ℚ)) := by
  simp only [tau,slack,sum_sub_distrib,verticesSum m,totalLoad,mul_sub,mul_one]
  ring

theorem cutCharge (d : Dual G X L w pot zt) (p : PM G X M) (i : S ∈ L) :
    zt S * ((boundary M S).card - (1 : ℚ)) ≤ tau X L pot zt - ∑ e ∈ M, w e := by
  have k := slackIdentity p.1 L w zt pot
  rw [p.2] at k
  rw [k]
  apply le_add_of_nonneg_of_le (sum_nonneg fun _ j => (d.2 _ (p.1.sub j)).2)
  apply single_le_sum _ i
  intro U t
  obtain ⟨s,o,n⟩ := d.1 U t
  have a := oddBoundary p s o
  have b : 1 ≤ ((boundary M U).card : ℚ) := by
    exact_mod_cast (by omega : 1 ≤ (boundary M U).card)
  exact mul_nonneg n (sub_nonneg.mpr b)

theorem heavyTight (d : Dual G X L w pot zt) (i : S ∈ L)
    (val : tau X L pot zt ≤ 1) (big : 1/2 < zt S) : Tight G X S := by
  intro M p
  obtain ⟨s,o,_⟩ := d.1 S i
  have a := oddBoundary p s o
  have b := cutCharge d p i
  have n : 0 ≤ ∑ e ∈ M, w e := sum_nonneg fun _ j => (d.2 _ (p.1.sub j)).1
  by_contra h
  have f : (3 : ℚ) ≤ (boundary M S).card := by
    exact_mod_cast (by omega : 3 ≤ (boundary M S).card)
  nlinarith


theorem optimumCross (d : Dual G X L w pot zt) (i : S ∈ L) (p : PM G X M)
    (val : tau X L pot zt = ∑ e ∈ M, w e) (pos : 0 < zt S) :
    (boundary M S).card = 1 := by
  obtain ⟨s,o,_⟩ := d.1 S i
  have a := oddBoundary p s o
  have b := cutCharge d p i
  by_contra h
  have f : (1 : ℚ) < (boundary M S).card := by
    exact_mod_cast (by omega : 1 < (boundary M S).card)
  have := mul_pos pos (sub_pos.mpr f)
  linarith

theorem loadTriangle (d : Dual G X L w pot zt) {b : V}
    (p : b ≠ x) (q : b ≠ y) (r : x ≠ y) :
    loadCut L zt {x,y} ≤ loadCut L zt {b,x} + loadCut L zt {b,y} := by
  unfold loadCut
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro S i
  have h := (d.1 S i).2.2
  simp only [pairCross p,pairCross q,pairCross r]
  by_cases u : b ∈ S <;> by_cases v : x ∈ S <;> by_cases k : y ∈ S <;>
    simp [u,v,k] <;> linarith

theorem deleteMetric (d : Dual G X L w pot zt) (i : x ∈ X) (j : y ∈ X)
    (r : x ≠ y) (has : HasPM G (X \ {x,y})) :
    pot x + pot y ≤ tau X L pot zt + loadCut L zt {x,y} := by
  obtain ⟨F,f,v⟩ := has
  let H := insert ({x,y} : Finset V) G
  have m : Match H F := f.mono (subset_insert _ _)
  have a : adj H x y := ⟨r,mem_insert_self _ _⟩
  obtain ⟨n,_,u⟩ := plusEdge m a (by simp [v]) (by simp [v])
  rw [v,show insert x (insert y (X \ {x,y})) = X by ext; simp; grind] at u
  have pm : PM H X (insert {x,y} F) := ⟨n,u⟩
  have pos : 0 ≤ ∑ S ∈ L, zt S * ((boundary (insert {x,y} F) S).card - (1 : ℚ)) := by
    apply sum_nonneg
    intro S k
    obtain ⟨s,o,t⟩ := d.1 S k
    have c := oddBoundary pm s o
    apply mul_nonneg t
    exact sub_nonneg.mpr (by exact_mod_cast (by omega :
      1 ≤ (boundary (insert {x,y} F) S).card))
  have h := slackIdentity n L w zt pot
  have ne : ({x,y} : Finset V) ∉ F := fun l => (show x ∉ verts F by simp [v])
    (memV.mpr ⟨_,l,mem_insert_self _ _⟩)
  have sf : 0 ≤ ∑ e ∈ F, slack L w pot zt e := sum_nonneg fun _ t => (d.2 _ (f.sub t)).2
  have wf : 0 ≤ ∑ e ∈ F, w e := sum_nonneg fun _ t => (d.2 _ (f.sub t)).1
  rw [u,sum_insert ne,sum_insert ne,show slack L w pot zt {x,y} =
    pot x + pot y - loadCut L zt {x,y} - w {x,y} by simp [slack,r]] at h
  linarith

theorem dualEdge (d : Dual G X L w pot zt) (a : adj G x y) :
    w {x,y} + loadCut L zt {x,y} ≤ pot x + pot y := by
  have t := (d.2 _ a.2).2
  rw [slack,sum_insert (by simp [a.1]),sum_singleton] at t
  linarith

theorem twoNeighbors {b : V} (d : Dual G X L w pot zt) (i : x ∈ X) (j : y ∈ X)
    (a : adj G b x) (c : adj G b y) (r : x ≠ y) (has : HasPM G (X \ {x,y})) :
    w {b,x} + w {b,y} - tau X L pot zt ≤ 2 * pot b := by
  linarith [dualEdge d a,dualEdge d c,loadTriangle d a.1 c.1 r,deleteMetric d i j r has]

end General
