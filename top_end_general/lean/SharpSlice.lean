module
public import HoleCharges

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {L : Edges V} {zv : Finset V → ℚ} {pot : V → ℚ} {u v w r : V}
  {R T' : Finset V}

structure SliceData (G M : Edges V) (X : Finset V) (x y : V) (L : Edges V)
    (pot : V → ℚ) (zv : Finset V → ℚ) : Prop where
  m : PM G (X \ {x,y}) M
  i : x ∈ X
  j : y ∈ X
  n : x ≠ y
  ok : ScoreOne G X M
  ns : ∀ S, ¬Split G M X S
  large : 10 < X.card
  d : Dual G X L (pmVec M) pot zv
  val : tau X L pot zv ≤ 1
  lam : Reduced X L x

theorem chargeLimit (q : SliceData G M X x y L pot zv)
    (c : ℚ) (fee : Finset V → ℚ) (cap : c ≤ 2)
    (bill : -pot x - pot y ≤ c + ∑ S ∈ L, zv S * fee S)
    (pay : ∀ S ∈ L, 0 < zv S → (boundary M S).Nonempty →
      zv S * (1 - (boundary M S).card + fee S) ≤ 0)
    (save : ∀ S ∈ L, boundary M S = ∅ → fee S ≤ 0 ∧ (c = 2 → S.card = 3 → fee S < 0)) :
    False := by
  have k := q.m.1.count
  have i := q.i
  have j := q.j
  have big := q.large
  rw [q.m.2,card_sdiff_of_subset (by simp [insert_subset_iff,i,j]),card_pair q.n] at k
  have odd (S) (a : S ∈ L) := And.intro (q.d.1 S a).1 (q.d.1 S a).2.1
  have len := chainLength q.m i j q.n q.lam odd
  have z (S) (a : S ∈ L) (b : boundary M S = ∅) : zv S ≤ 1/2 :=
    le_of_not_gt fun h => q.ns S ⟨(odd S a).1,(odd S a).2,(q.lam.2 S a).2.1,
      (q.lam.2 S a).2.2,heavyTight q.d a q.val h,b⟩
  let cost (S : Finset V) := zv S * (1 - (boundary M S).card : ℚ) + zv S * fee S
  let lim (S : Finset V) := if boundary M S = ∅ then (1/2 : ℚ) else 0
  have each (S) (a : S ∈ L) : cost S ≤ lim S := by
    have nn := (q.d.1 S a).2.2
    unfold cost lim
    split
    next b =>
      rw [b,card_empty,Nat.cast_zero,sub_zero,mul_one]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos nn (save _ a b).1) |>.trans (z _ a b)
    next b =>
      rcases nn.eq_or_lt with h|h
      · simp [← h]
      rw [← mul_add]
      exact pay S a h (ne_empty_iff_nonempty.mp b)
  have eq : (∑ S ∈ L, lim S) = ((zeroCuts L M).card : ℚ) * (1/2) := by
    simp [lim,← sum_filter,zeroCuts]
  have le := sum_le_sum each
  have b := selectedCost q.m i j q.n q.d (fun e t => by simp [pmVec,t])
  have lb : (M.card : ℚ) ≤ 1 + c + ∑ S ∈ L, cost S := by
    unfold cost
    rw [sum_add_distrib]
    linarith only [b,bill,q.val]
  have l : ((zeroCuts L M).card : ℚ) + 1 ≤ M.card := by
    exact_mod_cast (show (zeroCuts L M).card + 1 ≤ M.card by omega)
  have low : (5 : ℚ) ≤ M.card := by exact_mod_cast (show 5 ≤ M.card by omega)
  have high : c = 2 := by linarith
  have full := (sum_eq_sum_iff_of_le each).mp (by linarith)
  have proper (S) (s : S ∈ zeroCuts L M) : 5 ≤ S.card := by
    obtain ⟨a,t⟩ := mem_filter.mp s
    have e := full S a
    simp [cost,lim,t] at e
    have nz : 0 < zv S := lt_of_le_of_ne (q.d.1 S a).2.2 fun h => by
      rw [← h] at e; norm_num at e
    have ne : S.card ≠ 3 := fun r => by
      have bad := mul_neg_of_pos_of_neg nz ((save _ a t).2 high r)
      linarith [z _ a t]
    have := (q.lam.2 S a).2.1
    have := (odd S a).2
    omega
  have small : (zeroCuts L M).card ≤ M.card - 2 := by
    rw [← card_range (M.card-2)]
    apply card_le_card_of_injOn (fun S => (S.card-5)/2)
    · intro S p
      have a := (mem_filter.mp p).1
      have b := (q.lam.2 S a).2.2
      rw [card_sdiff_of_subset (odd S a).1] at b
      apply mem_range.mpr
      change (S.card-5)/2 < M.card-2
      omega
    intro S s T t e
    have a := (mem_filter.mp s).1
    have b := (mem_filter.mp t).1
    have := (odd S a).2
    have := (odd T b).2
    have := proper S s
    have := proper T t
    change (S.card-5)/2 = (T.card-5)/2 at e
    rcases q.lam.1 _ a _ b with h|h|h
    · exact eq_of_subset_of_card_le h (by omega)
    · exact (eq_of_subset_of_card_le h (by omega)).symm
    exact (disjoint_left.mp h (zeroChain q.m i j q.n q.lam odd _ s)
      (zeroChain q.m i j q.n q.lam odd _ t)).elim
  have lt : ((zeroCuts L M).card : ℚ) + 2 ≤ M.card := by
    exact_mod_cast (show (zeroCuts L M).card + 2 ≤ M.card by omega)
  have smallM : M.card ≤ 4 := markerBounds _ (.inr (.inr (by linarith)))
  omega

theorem muBounds (e S : Finset V) : 0 ≤ mu e S ∧ mu e S ≤ 1 := by
  unfold mu; split <;> simp

theorem muLoad (L : Edges V) (zv : Finset V → ℚ) (e : Finset V) :
    ∑ S ∈ L, zv S * mu e S = loadCut L zv e := by simp [mu,loadCut]

theorem armBound (h : Arm G M X R u a b pot) (d : Dual G X L (pmVec M) pot zv)
    (val : tau X L pot zv ≤ 1) :
    -pot u ≤ 1 + (loadCut L zv {a,b} - loadCut L zv {u,a}) := by
  obtain ⟨F,f,i⟩ := h.extendible
  have sub : PM G (X \ {a,b}) (F \ {{a,b}}) :=
    ⟨f.1.part sdiff_subset,by rw [complementVerts f.1 (singleton_subset_iff.mpr i),f.2]; simp [verts]⟩
  have z := deleteMetric d h.left h.right h.edge.1 ⟨_,sub⟩
  linarith [dualEdge d h.root,(d.2 _ h.root.2).1,h.nonneg]

theorem armPays (q : SliceData G M X x y L pot zv) (h : Arm G M X R u a b pot)
    (k : S ∈ L) (pos : 0 < zv S) (n : (boundary M S).Nonempty) :
    mu {a,b} S ≤ ((boundary M S).card : ℚ) - 1 := by
  have z := card_pos.mpr n
  unfold mu
  split
  next c =>
    obtain ⟨F,f,i⟩ := h.extendible
    have ne := noSingleAllowed q.m q.i q.j q.n q.ok f h.selected i (q.d.1 S k).1
      (q.d.1 S k).2.1 (q.lam.2 S k).2.1 (q.lam.2 S k).2.2 c
      (optimumSingle q.d q.val f h.selected i k pos)
    have le : (2 : ℚ) ≤ (boundary M S).card := by exact_mod_cast (by omega : 2 ≤ (boundary M S).card)
    linarith
  have le : (1 : ℚ) ≤ (boundary M S).card := by exact_mod_cast z
  linarith

theorem noFee (h : e ∈ M) (t : boundary M S = ∅) : mu e S = 0 :=
  ite_eq_right fun c => (eq_empty_iff_forall_notMem.mp t e) (mem_filter.mpr ⟨h,c⟩)



theorem sharedLink (q : SliceData G M X x y L pot zv) (h : Arm G M X R x a b pot)
    (k : Arm G M X T y u v pot) (eq : ({a,b} : Finset V) = {u,v}) : False := by
  have g := armBound h q.d q.val
  have l := armBound k q.d q.val
  have ha : u ∈ ({a,b} : Finset V) := by rw [eq]; simp
  rcases mem_insert.mp ha with t|t
  · subst u
    rw [← eq] at l
    apply chargeLimit q 2 (fun S => 2*mu {a,b} S - mu {x,y} S) le_rfl
    · simp only [mul_sub,mul_left_comm (zv _) (2 : ℚ),sum_sub_distrib,← mul_sum,muLoad]
      have t := loadTriangle q.d h.root.1.symm k.root.1.symm q.n
      rw [pair_comm a x,pair_comm a y] at t
      linarith
    · intro S i pos nz
      have f := armPays q h i pos nz
      have upper := (muBounds {a,b} S).2
      have nn := (muBounds {x,y} S).1
      by_cases t : (boundary M S).card = 1
      · apply mul_nonpos_of_nonneg_of_nonpos pos.le
        rw [t] at f ⊢; norm_num at f ⊢; linarith
      by_cases odd : (boundary M S).card % 2 = 1
      · refine le_trans ?_ (markerThreeCharge pos.le odd (fun _ => t))
        exact mul_le_mul_of_nonneg_left (by linarith) pos.le
      have a := shoreCount q.m.1 S
      have s := (q.d.1 S i).1
      have o := (q.d.1 S i).2.1
      rw [q.m.2,show (X \ {x,y}) ∩ S = S \ {x,y} by ext; simp; grind] at a
      have := card_sdiff_add_card_inter S {x,y}
      have b := card_le_card (inter_subset_right : S ∩ {x,y} ⊆ ({x,y} : Finset V))
      rw [card_pair q.n] at b
      have c : crosses S {x,y} := by unfold crosses; rw [inter_comm]; omega
      have z := card_pos.mpr nz
      have le : (2 : ℚ) * 1 ≤ (boundary M S).card := by
        rw [mul_one]; exact_mod_cast (by omega : 2 ≤ (boundary M S).card)
      refine le_trans ?_ (markerTwoCharge pos.le z.ne' (fun _ e => (t e).elim) le)
      rw [show mu {x,y} S = 1 from ite_eq_left c]
      exact mul_le_mul_of_nonneg_left (by linarith) pos.le
    intro S i t
    have c := splitSeparates q.m q.i q.j q.n (q.d.1 S i).1 (q.d.1 S i).2.1 t
    rw [noFee h.selected t,show mu {x,y} S = 1 from ite_eq_left c]
    norm_num
  have ub := mem_singleton.mp t
  subst u
  obtain ⟨F,f,j⟩ := h.extendible
  have sub : PM G (X \ {a,b}) (F \ {{a,b}}) :=
    ⟨f.1.part sdiff_subset,by rw [complementVerts f.1 (singleton_subset_iff.mpr j),f.2]; simp [verts]⟩
  have z := deleteMetric q.d h.left h.right h.edge.1 ⟨_,sub⟩
  apply chargeLimit q 1 (mu {a,b}) (by norm_num)
  · rw [muLoad]
    have nn (e) : 0 ≤ loadCut L zv e := by
      rw [← muLoad]; exact sum_nonneg fun S i => mul_nonneg (q.d.1 S i).2.2 (muBounds _ _).1
    linarith [dualEdge q.d h.root,dualEdge q.d k.root,q.val,(q.d.2 _ h.root.2).1,
      (q.d.2 _ k.root.2).1,nn {x,a},nn {y,b}]
  · intro S i pos nz
    exact mul_nonpos_of_nonneg_of_nonpos pos.le (by linarith [armPays q h i pos nz])
  intro S _ t
  rw [noFee h.selected t]
  norm_num

theorem twoArmBill (d : Dual G X L (pmVec M) pot zv) (val : tau X L pot zv ≤ 1)
    (h : Arm G M X R x a b pot) (k : Arm G M X R x u v pot)
    (ne : ({a,b} : Finset V) ≠ {u,v}) :
    -2 * pot x ≤ 2 + ((∑ e ∈ ({ {a,b},{u,v} } : Edges V), loadCut L zv e) -
      loadCut L zv {x,a} - loadCut L zv {x,u}) := by
  rw [sum_insert (by simp [ne]),sum_singleton]
  linarith [armBound h d val,armBound k d val]

theorem gateDiscount (q : SliceData G M X x y L pot zv)
    (h : Arm G M X R y a b pot) (k : Arm G M X R y u v pot)
    (ne : ({a,b} : Finset V) ≠ {u,v}) (i : S ∈ L) (t : boundary M S = ∅) (s : S.card = 3) :
    0 < mu {y,a} S + mu {y,u} S := by
  have z := zeroChain q.m q.i q.j q.n q.lam (fun _ j => ⟨(q.d.1 _ j).1,(q.d.1 _ j).2.1⟩)
    S (mem_filter.mpr ⟨i,t⟩)
  by_cases g : crosses S {y,a}
  · rw [show mu {y,a} S = 1 from ite_eq_left g]; linarith [(muBounds {y,u} S).1]
  by_cases f : crosses S {y,u}
  · rw [show mu {y,u} S = 1 from ite_eq_left f]; linarith [(muBounds {y,a} S).1]
  have av : a ∈ S := by_contra fun n => g ((pairCross h.root.1).mpr (.inl ⟨z,n⟩))
  have uv : u ∈ S := by_contra fun n => f ((pairCross k.root.1).mpr (.inl ⟨z,n⟩))
  have sel (e) (j : e ∈ M) (w : V) (l : w ∈ e) (b : w ∈ S) : e ∈ inside M S :=
    mem_filter.mpr ⟨j,(crossOrInside (q.m.1.two _ j) l b).resolve_right
      fun c => (eq_empty_iff_forall_notMem.mp t _) (mem_filter.mpr ⟨j,c⟩)⟩
  have a' := sel _ h.selected _ (mem_insert_self _ _) av
  have b' := sel _ k.selected _ (mem_insert_self _ _) uv
  have count := shoreCount q.m.1 S
  have bound := card_le_card (inter_subset_right : verts M ∩ S ⊆ S)
  exact (ne (card_le_one.mp (by omega : (inside M S).card ≤ 1) _ a' _ b')).elim

theorem twoForks (q : SliceData G M X x y L pot zv)
    (f : Fork G M X x pot) (g : Fork G M X y pot) : False := by
  obtain ⟨R,a,b,u,v,h,k,_,ne⟩ := f
  obtain ⟨T,c,d,w,r,s,t,_,nt⟩ := g
  let A : Edges V := {{a,b},{u,v}}
  let B : Edges V := {{c,d},{w,r}}
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro e i j
    simp only [A,B,mem_insert,mem_singleton] at i j
    rcases i with rfl|rfl <;> rcases j with eq|eq
    · exact sharedLink q h s eq
    · exact sharedLink q h t eq
    · exact sharedLink q k s eq
    exact sharedLink q k t eq
  let D := A ∪ B
  have sub : D ⊆ M := union_subset (by simp [A,insert_subset_iff,h.selected,k.selected])
    (by simp [B,insert_subset_iff,s.selected,t.selected])
  let fee (S : Finset V) := ((∑ e ∈ D, mu e S) - mu {x,a} S - mu {x,u} S -
    mu {y,c} S - mu {y,w} S) / 2
  have sum (S) : (∑ e ∈ D, mu e S) = ((boundary D S).card : ℚ) := by
    simp [mu,boundary]
  apply chargeLimit q 2 fee le_rfl
  · have p : (∑ S ∈ L, zv S * ∑ e ∈ D, mu e S) = ∑ e ∈ D, loadCut L zv e := by
      simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun e _ => muLoad L zv e
    simp only [fee,← mul_div_assoc,mul_sub]
    simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib,p,muLoad]
    rw [show D = A ∪ B from rfl,sum_union dis]
    unfold A B
    linarith only [twoArmBill q.d q.val h k ne,twoArmBill q.d q.val s t nt]
  · intro S i pos nz
    have l : ((boundary D S).card : ℚ) ≤ (boundary M S).card := by
      exact_mod_cast card_le_card (filter_subset_filter (crosses S) sub)
    have nn := (muBounds {x,a} S).1
    have nn' := (muBounds {x,u} S).1
    have yy := (muBounds {y,c} S).1
    have yy' := (muBounds {y,w} S).1
    have none (one : (boundary M S).card = 1) : (∑ e ∈ D, mu e S) / 2 = 0 := by
      rw [show D = A ∪ B from rfl,sum_union dis]
      unfold A B
      rw [sum_insert (by simp [ne]),sum_singleton,sum_insert (by simp [nt]),sum_singleton]
      have p := armPays q h i pos nz
      have p' := armPays q k i pos nz
      have u' := armPays q s i pos nz
      have v' := armPays q t i pos nz
      rw [one] at p p' u' v'
      push_cast at p p' u' v'
      linarith [(muBounds {a,b} S).1,(muBounds {u,v} S).1,
        (muBounds {c,d} S).1,(muBounds {w,r} S).1]
    refine le_trans ?_ (markerTwoCharge pos.le (card_pos.mpr nz).ne' (fun _ => none) ?_)
    · unfold fee
      exact mul_le_mul_of_nonneg_left (by linarith) pos.le
    rw [sum]; linarith
  intro S i z
  have zero : boundary D S = ∅ := eq_empty_iff_forall_notMem.mpr fun e j =>
    (eq_empty_iff_forall_notMem.mp z e) (filter_subset_filter (crosses S) sub j)
  unfold fee
  rw [sum,zero,card_empty,Nat.cast_zero]
  have p := (muBounds {x,a} S).1
  have p' := (muBounds {x,u} S).1
  constructor
  · linarith [(muBounds {y,c} S).1,(muBounds {y,w} S).1]
  intro _ sz
  linarith [gateDiscount q s t nt i z sz]

theorem oneFork (q : SliceData G M X x y L pot zv) (h : Arm G M X R u a b pot)
    (le : -pot x - pot y ≤ 1/2 - pot u) : False := by
  apply chargeLimit q (3/2) (mu {a,b}) (by norm_num)
  · rw [muLoad]
    have nn : 0 ≤ loadCut L zv {u,a} := by
      rw [← muLoad]; exact sum_nonneg fun S i => mul_nonneg (q.d.1 S i).2.2 (muBounds _ _).1
    linarith [armBound h q.d q.val]
  · intro S i pos nz
    exact mul_nonpos_of_nonneg_of_nonpos pos.le (by linarith [armPays q h i pos nz])
  intro S _ t
  rw [noFee h.selected t]
  norm_num

theorem sharpSlice (g : Simple G) (v : verts G ⊆ X) (p : Elementary G X)
    (i : x ∈ X) (j : y ∈ X) (n : x ≠ y) (m : PM G (X \ {x,y}) M)
    (ok : ScoreOne G X M) (ns : ∀ S, ¬Split G M X S) : X.card ≤ 10 := by
  by_contra! large
  obtain ⟨L,u,z,l,d,b⟩ := laminarScore g v p.1 i ok
  have q : SliceData G M X x y L u z := ⟨m,i,j,n,ok,ns,large,d,b,l⟩
  have m' : PM G (X \ {y,x}) M := by rw [pair_comm]; exact m
  rcases le_or_gt (-1) (2 * u x) with a|a <;> rcases le_or_gt (-1) (2 * u y) with h|h
  · have := (ordinarySlice m i j n d (fun e t => by simp [pmVec,t]) b a h l ns).2
    omega
  · obtain ⟨_,_,_,_,_,t,_⟩ := negativeFork p j m' i n.symm ok ns large d b h
    exact oneFork q t (by linarith)
  · obtain ⟨_,_,_,_,_,t,_⟩ := negativeFork p i m j n ok ns large d b a
    exact oneFork q t (by linarith)
  exact twoForks q (negativeFork p i m j n ok ns large d b a)
    (negativeFork p j m' i n.symm ok ns large d b h)

theorem sliceTwelve (g : Simple G) (v : verts G ⊆ X) (p : Elementary G X)
    (i : x ∈ X) (j : y ∈ X) (n : x ≠ y) (m : PM G (X \ {x,y}) M)
    (ok : ScoreOne G X M) (ns : ∀ S, ¬Split G M X S) : X.card ≤ 12 :=
  (sharpSlice g v p i j n m ok ns).trans (by decide)

end General
