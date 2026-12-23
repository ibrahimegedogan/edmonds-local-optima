module
public import WallCounts
public import WallClosure
public import Consequences

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
namespace Wall
namespace Data
open Layers
variable (a : Data) (d : ℕ)

abbrev O := Fin a.s ⊕ a.V
abbrev L := Row a.O d a.s
abbrev R := Col a.O d a.s
abbrev E := Edges (a.L d) (a.R d)
def graph : Graph (a.L d) (a.R d)
  | .inl z,.inl j => j.1.val ≤ level z
  | .inl z,.inr (.inr (.inl _)) => level z = d
  | .inl _,_ => False
  | .inr (.inl _),_ => True
  | .inr (.inr i),.inr (.inr (.inr j)) => a.F i j
  | .inr (.inr _),.inr (.inl _) => False
  | .inr (.inr _),_ => True

theorem order : Fintype.card (a.L d) = (d+3)*a.s+1+a.e := by
  rw [count_rows]
  unfold O
  rw [Fintype.card_sum,Fintype.card_fin,a.size,Nat.add_mul]
  omega

def pack (T : Finset a.V) : Finset (a.R d) :=
  univ.disjSum (embedR Unit (univ.disjSum T))

theorem packCard (T : Finset a.V) : (a.pack d T).card = (d+1)*a.s+T.card := by
  simp [pack,Key,Nat.succ_mul,add_assoc]

def core (S : Finset (a.L d)) := univ.filter fun i : a.V => Sum.inr (Sum.inr i) ∈ S

theorem capacity {S : Finset (a.L d)}
    (no : ∀ i : Fin a.s, Sum.inr (Sum.inl i) ∉ S) :
    S.card ≤ 1+d*a.s+(a.core d S).card := by
  have l : S ⊆ (X a.O d a.s d) ∪ embedR _ (embedR _ (a.core d S)) := by
    rintro (i|i|i) h
    · exact mem_union_left _ (inX.mpr (level_le i))
    · exact (no i h).elim
    · exact mem_union_right _ (er_mem.mpr (er_mem.mpr (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have := (card_le_card l).trans (card_union_le _ _)
  simpa only [Xsize,min_self,er_size] using this

theorem packed {S : Finset (a.L d)} {T : Finset a.V}
    (ne : T.Nonempty) (sub : T ⊆ a.core d S) :
    a.pack d (neighbors a.F T) ⊆ neighbors (a.graph d) S := by
  obtain ⟨u,hu⟩ := ne
  have h := (mem_filter.mp (sub hu)).2
  rintro (j|j|j|j) f
  · exact nb.mpr ⟨_,h,trivial⟩
  · simp [pack] at f
  · exact nb.mpr ⟨_,h,trivial⟩
  · obtain ⟨i,hi,g⟩ := nb.mp (inr_mem_disjSum.mp (er_mem.mp (inr_mem_disjSum.mp f)))
    exact nb.mpr ⟨_,(mem_filter.mp (sub hi)).2,g⟩

theorem surplus : Surplus (a.graph d) (a.s-1) := by
  intro S ne
  have w := a.wide
  by_cases p : ∃ i : Fin a.s, Sum.inr (Sum.inl i) ∈ S
  · obtain ⟨i,h⟩ := p
    have t : neighbors (a.graph d) S = univ := eq_univ_of_forall fun j => nb.mpr ⟨_,h,trivial⟩
    rw [t,card_univ,← balanced]
    exact min_le_left _ _
  push Not at p
  rcases (a.core d S).eq_empty_or_nonempty with z|b
  · have no (i : a.O) (hi : Sum.inr i ∈ S) : False := by
      cases i with
      | inl i => exact p _ hi
      | inr i =>
        have l : i ∈ a.core d S := mem_filter.mpr ⟨mem_univ _,hi⟩
        simp [z] at l
    have n : (lefts S).Nonempty := by
      obtain ⟨i|i,h⟩ := ne
      · exact ⟨i,in_lefts.mpr h⟩
      exact (no _ h).elim
    obtain ⟨u,hu,max⟩ := exists_max_image _ level n
    have sub : S ⊆ X a.O d a.s (level u) := by
      rintro (i|i) h
      · exact inX.mpr (max i (in_lefts.mpr h))
      exact (no i h).elim
    have sz := card_le_card sub
    rw [Xsize,min_eq_right (level_le u)] at sz
    have h := in_lefts.mp hu
    rcases eq_or_lt_of_le (level_le u) with eq|lt
    · have l : a.pack d ∅ ⊆ neighbors (a.graph d) S := by
        rintro (j|j|j|j) f
        · exact nb.mpr ⟨_,h,show j.1.val ≤ level u by omega⟩
        · simp [pack] at f
        · exact nb.mpr ⟨_,h,eq⟩
        · simp [pack] at f
      have := card_le_card l
      rw [packCard,Nat.succ_mul] at this
      rw [eq] at sz
      omega
    · have l : C a.O d a.s (level u+1) ⊆ neighbors (a.graph d) S := by
        rintro (j|j) f
        · exact nb.mpr ⟨_,h,Nat.le_of_lt_succ (inC.mp f)⟩
        exact (notC f).elim
      have := card_le_card l
      rw [Csize,min_eq_right lt,Nat.succ_mul] at this
      omega
  · have l := card_le_card (a.packed d b (Subset.refl _))
    have q : a.core d S ⊆ neighbors a.F (a.core d S) := fun i h => nb.mpr ⟨_,h,a.diag i⟩
    have := card_le_card q
    have := a.capacity d p
    rw [packCard,Nat.succ_mul] at l
    omega

theorem perfect : HasPerfect (a.graph d) := (a.surplus d).perfect (balanced _ _ _)
theorem connected : Connected (a.graph d) := by
  have := a.wide
  exact (a.surplus d).connected (by omega) (by rw [a.order]; omega) (balanced _ _ _)

theorem exactDegree : (neighbors (a.graph d) {x a.O d a.s}).card = a.s := by
  by_cases dz : d = 0
  · subst d
    have eq : neighbors (a.graph 0) {x a.O 0 a.s} = a.pack 0 ∅ := by
      ext (j|j|j|j)
      · exact Fin.elim0 j.1
      all_goals simp [x,graph,level,pack]
    simp [eq,packCard]
  · have eq : neighbors (a.graph d) {x a.O d a.s} = C a.O d a.s 1 := by
      ext (j|j|j|j) <;> simp [x,graph,level]; omega
    rw [eq,Csize,min_eq_right (by omega),one_mul]

theorem tight : ¬ Surplus (a.graph d) a.s := by
  intro h
  have l := h _ (singleton_nonempty (x a.O d a.s))
  rw [a.exactDegree,card_singleton,a.order,Nat.add_mul] at l
  omega

variable {a d} {M : a.E d}

theorem forced (v : Local (a.graph d) M (d+3)) (f : M.card < Fintype.card (a.L d)) :
    freeL M = {x a.O d a.s} ∧ freeR M = {y a.O d a.s} ∧ M.card+1 = Fintype.card (a.L d) := by
  have w := a.wide
  have small (u : a.L d) (h : u ∈ freeL M) : u = x a.O d a.s := by
    have b := rowBound v (a.surplus d) (by omega) (a.order d) (by omega) (free_l.mp h)
    rcases u with (z|i|i)
    · by_cases l : level z = 0
      · rw [level_zero l]; rfl
      have := level_le z
      rcases eq_or_lt_of_le this with e|lt
      · have sub : a.pack d ∅ ⊆ neighbors (a.graph d) {Sum.inl z} := by
          rintro (j|j|j|j) hj
          · exact nb.mpr ⟨_,mem_singleton_self _,show j.1.val ≤ level z by omega⟩
          · simp [pack] at hj
          · exact nb.mpr ⟨_,mem_singleton_self _,e⟩
          · simp [pack] at hj
        have t := (card_le_card sub).trans b
        rw [packCard,Nat.succ_mul] at t
        have q := Nat.mul_le_mul_right a.s (show 1 ≤ d by omega)
        rw [one_mul] at q
        omega
      · have sub : C a.O d a.s 2 ⊆ neighbors (a.graph d) {Sum.inl z} := by
          rintro (j|j) hj
          · have := inC.mp hj
            exact nb.mpr ⟨_,mem_singleton_self _,show j.1.val ≤ level z by omega⟩
          exact (notC hj).elim
        have t := (card_le_card sub).trans b
        rw [Csize,min_eq_right (by omega)] at t
        omega
    · have q : neighbors (a.graph d) {Sum.inr (Sum.inl i)} = univ :=
        eq_univ_of_forall fun _ => nb.mpr ⟨_,mem_singleton_self _,trivial⟩
      rw [q,card_univ,← balanced,a.order,Nat.add_mul] at b
      omega
    · have t := card_le_card (a.packed d (singleton_nonempty i)
        (S := {Sum.inr (Sum.inr i)}) (by simp [core]))
      have q : a.D ⊆ neighbors a.F {i} := fun j hj => nb.mpr ⟨_,mem_singleton_self _,a.toD i hj⟩
      have u := card_le_card q
      rw [a.dSize] at u
      rw [packCard,Nat.succ_mul] at t
      omega
  have r := v.1.fr
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (freeL M).card by omega)
  have fx : freeL M = {x a.O d a.s} := by
    ext u
    rw [mem_singleton]
    exact ⟨small u,fun e => (e.trans (small _ hi).symm).symm ▸ hi⟩
  rw [fx,card_singleton] at r
  have c := v.1.fc
  rw [← balanced] at c
  change _ = Fintype.card (a.L d) at c r
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (freeR M).card = 1 by omega)
  refine ⟨fx,?_,by omega⟩
  have b := colBound v (a.surplus d) (by omega) f (a.order d) (by omega)
    (y := j) (free_r.mp (by simp [hj]))
  rw [hj]
  by_cases eq : j = y a.O d a.s
  · rw [eq]
  have sub : embedR (Special d a.s) ((univ : Finset (Fin a.s)).disjSum a.H) ⊆
      univ.filter fun u => a.graph d u j := by
    rintro (u|u|u) h
    · exact (er_no h).elim
    · exact mem_filter.mpr ⟨mem_univ _,trivial⟩
    · have q := inr_mem_disjSum.mp (er_mem.mp h)
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rcases j with j|j|j|j
      · trivial
      · exact (eq rfl).elim
      · trivial
      · exact a.fromH q j
  have t := (card_le_card sub).trans b
  rw [er_size,card_disjSum,card_univ,Fintype.card_fin,a.hSize] at t
  omega

theorem extract (v : Local (a.graph d) M (d+3)) (f : M.card < Fintype.card (a.L d)) :
    Square a.A a.p := by
  have w := a.wide
  let S := reached (a.graph d) M (d+1)
  have no (i : Fin a.s) (h : Sum.inr (Sum.inl i) ∈ S) : False := by
    have fy : y a.O d a.s ∉ cols M := free_r.mp (by rw [(forced v f).2.1]; simp)
    exact v.2 (((in_reached.mp h).hit v.1 trivial fy).mono (by omega))
  have c := a.capacity d no
  have l := (layers v (a.surplus d) (by omega) f (a.order d) (show d+1 ≤ d+3 by omega)).1
  rw [Nat.succ_mul] at l
  obtain ⟨T,sub,ct⟩ := exists_subset_card_eq (show a.s ≤ (a.core d S).card by
    change 1+_ ≤ S.card at l; omega)
  have b := card_le_card (a.packed d (card_pos.mp (by omega)) sub)
  rw [packCard] at b
  have r := (fronts v (a.surplus d) (by omega) f (a.order d) (show d+1 < d+3 by omega)).2
  rw [Nat.succ_mul] at r
  change _ ≤ (neighbors (a.graph d) (reached _ _ (d+1))).card at b
  obtain ⟨I,J,i,j,t,_⟩ := (a.closure ct).mp (by omega)
  exact ⟨I,J,i,j,t⟩

def route (a : Data) (T : Finset a.V) : Graph a.O a.O
  | .inl _, .inl _ => False
  | .inl _, .inr j => j ∉ T
  | .inr i, .inl _ => i ∈ T
  | .inr i, .inr j => i ∉ T ∧ a.F i j

theorem routed {T : Finset a.V} (sz : T.card = a.s) (inc : a.D ⊆ T) (out : Disjoint T a.H) :
    HasPerfect (a.route T) := by
  let P : Finset a.O := embedL _ univ
  let B := univ \ (T ∪ a.H)
  let X : Finset a.O := univ.disjSum (univ \ T)
  let Y : Finset a.O := embedR _ univ
  have bs : B.card = a.s-a.t := by
    unfold B
    rw [card_sdiff_of_subset (subset_univ _),card_univ,a.size,card_union_of_disjoint out,sz,a.hSize]
    omega
  have ps : P.card = a.s := by simp [P]
  have eq : X.card = Y.card := by
    simp only [X,Y,card_disjSum,er_size,card_sdiff_of_subset (subset_univ _),card_univ,
      Fintype.card_fin,a.size,sz]
    omega
  obtain ⟨W,v⟩ : ∃ W, Block (a.route T) W X Y := by
    apply hall eq
    intro S sub
    by_cases h : ∃ i ∈ a.H, Sum.inr i ∈ S
    · obtain ⟨i,hi,r⟩ := h
      have l : Y ⊆ neighbors (a.route T) S ∩ Y := by
        rintro (j|j) hj
        · exact (er_no hj).elim
        exact mem_inter.mpr ⟨nb.mpr ⟨_,r,⟨disjoint_right.mp out hi,a.fromH hi j⟩⟩,hj⟩
      exact (card_le_card sub).trans (eq.le.trans (card_le_card l))
    have b : S ⊆ univ.disjSum B := by
      rintro (i|i) hi
      · simp
      have t := (mem_sdiff.mp (inr_mem_disjSum.mp (sub hi))).2
      exact inr_mem_disjSum.mpr (mem_sdiff.mpr ⟨mem_univ _,fun u =>
        (mem_union.mp u).elim t (fun m => h ⟨i,m,hi⟩)⟩)
    have p (i : Fin a.s) (hi : Sum.inl i ∈ S) :
        embedR (Fin a.s) (univ \ T) ⊆ neighbors (a.route T) S ∩ Y := by
      rintro (j|j) hj
      · exact (er_no hj).elim
      exact mem_inter.mpr ⟨nb.mpr ⟨_,hi,(mem_sdiff.mp (er_mem.mp hj)).2⟩,by simp [Y]⟩
    have q (i : a.V) (hi : Sum.inr i ∈ S) :
        embedR (Fin a.s) a.D ⊆ neighbors (a.route T) S ∩ Y := by
      rintro (j|j) hj
      · exact (er_no hj).elim
      have t := (mem_sdiff.mp (inr_mem_disjSum.mp (sub hi))).2
      exact mem_inter.mpr ⟨nb.mpr ⟨_,hi,⟨t,a.toD i (er_mem.mp hj)⟩⟩,by simp [Y]⟩
    by_cases l : ∃ i, Sum.inl i ∈ S
    · obtain ⟨i,hi⟩ := l
      by_cases m : ∃ j, Sum.inr j ∈ S
      · obtain ⟨j,hj⟩ := m
        have dj : Disjoint (embedR (Fin a.s) (univ \ T)) (embedR (Fin a.s) a.D) := by
          apply disjoint_left.mpr
          rintro (u|u) r t
          · exact er_no r
          exact (mem_sdiff.mp (er_mem.mp r)).2 (inc (er_mem.mp t))
        have t := card_le_card (union_subset (p _ hi) (q _ hj))
        rw [card_union_of_disjoint dj,er_size,er_size,card_sdiff_of_subset (subset_univ _),
          card_univ,a.size,sz,a.dSize] at t
        have u := card_le_card b
        rw [card_disjSum,card_univ,Fintype.card_fin,bs] at u
        omega
      · have u : S ⊆ P := by
          rintro (j|j) hj
          · simp [P]
          exact (m ⟨j,hj⟩).elim
        have t := card_le_card (p _ hi)
        rw [er_size,card_sdiff_of_subset (subset_univ _),card_univ,a.size,sz] at t
        have := card_le_card u
        omega
    · rcases S.eq_empty_or_nonempty with z|⟨i|i,hi⟩
      · simp [z]
      · exact (l ⟨i,hi⟩).elim
      have u : S ⊆ embedR (Fin a.s) B := by
        rintro (j|j) hj
        · exact (l ⟨j,hj⟩).elim
        exact er_mem.mpr (inr_mem_disjSum.mp (b hj))
      have t := card_le_card (q _ hi)
      have f := card_le_card u
      rw [er_size,a.dSize] at t
      rw [er_size,bs] at f
      omega
  obtain ⟨U,u⟩ := box (G := a.route T) (X := embedR (Fin a.s) T) (Y := P)
    (by rw [er_size,sz,ps]) (by
      rintro (i|i) hi (j|j) hj <;> simp [P] at hi hj
      exact hi)
  obtain ⟨N,n,_,_⟩ := v.combine u (by
    apply disjoint_left.mpr
    rintro (i|i) <;> simp [X]) (by
    apply disjoint_left.mpr
    rintro (i|i) <;> simp [P,Y])
  refine ⟨N,n.1,?_,?_⟩
  · rw [n.2.1]; ext (i|i) <;> simp [X]
    exact or_iff_not_imp_left.mpr not_not.mp
  · rw [n.2.2]; ext (i|i) <;> simp [Y,P]

open Layers.Frame
variable {T : Finset a.V} {W : Edges a.O a.O}

theorem liftValid (v : Valid (a.route T) W) (d : ℕ) :
    Valid (a.graph d) (witness W d a.s) := by
  constructor
  · rintro ((x|i)|z) (b|y|j) e <;> simp [witness] at e
    · subst b; exact show i.1.val ≤ i.1.val+1 by omega
    have := v.edge e
    cases z <;> cases j <;> simp [graph,route] at this ⊢
    exact this.2
  · rintro ((x|i)|z) (b|y|j) (c|t|l) e f <;> simp [witness] at e f ⊢
    · exact e.symm.trans f
    · exact v.left e f
  · rintro (b|y|j) ((x|i)|z) ((u|r)|l) e f <;> simp [witness] at e f ⊢
    · exact e.trans f.symm
    · exact v.right e f

/-- A Boolean-strengthened invariant. At strength one, the selected set is closed. -/
def height (a : Data) (d : ℕ) (T : Finset a.V) (c : ℕ) : a.L d → ℕ
  | .inl z => level z
  | .inr (.inl _) => d+2+c
  | .inr (.inr i) => if i ∈ T then d+1 else d+2

theorem late {c : ℕ} (hc : c ≤ 1) (closed : c = 1 → neighbors a.F T ⊆ T)
    (v : Valid (a.route T) W) (p : Perfect W) {n : ℕ} {u : a.L d}
    (r : Reach (a.graph d) (witness W d a.s) n u) : a.height d T c u ≤ n := by
  induction r with
  | @free n u f =>
    have b := free_l.mpr f
    rw [(w_free p).1,mem_singleton] at b
    subst u; exact Nat.zero_le _
  | @step n r j i _ e m ih =>
    rcases i with (x|t)|i <;> rcases j with b|y|j <;> simp [witness] at m
    · subst b
      change t.1.val+1 ≤ n+1
      rcases r with z|z|z <;> simp [height,graph] at ih e ⊢
      all_goals first | omega | split at ih <;> omega
    have h := v.edge m
    rcases i with i|i <;> rcases j with j|j <;> simp [route,height] at h ⊢
    · rcases r with z|z|z <;> simp [height,graph] at e ih
      · omega
      split at ih
      next hz =>
        by_cases q : c = 1
        · exact (h (closed q (nb.mpr ⟨_,hz,e⟩))).elim
        omega
      omega
    · rw [ite_eq_left h]
      rcases r with z|z|z <;> simp [height,graph] at e ih
      all_goals first | omega | split at ih <;> omega
    · rw [ite_eq_right h.1]
      rcases r with z|z|z <;> simp [height,graph] at e ih
      all_goals first | omega | split at ih <;> omega

theorem liftCost (a : Data) (d : ℕ) {I J : Finset (Fin a.h)} {c : ℕ}
    (i : I.card = a.p) (j : J.card = a.p) (hc : c ≤ 1)
    (ok : c = 1 → ∀ u ∈ I, ∀ v ∈ J, a.A u v) :
    (↑(d+2+c) : ℕ∞) < worst (a.graph d) := by
  obtain ⟨W,v,p⟩ := routed (a.selectionSize i j)
    (by rintro (u|u|u) <;> simp [D,selection,group])
    (by apply disjoint_left.mpr; rintro (u|u|u) <;> simp [H,selection,group])
  have t := liftValid v d
  have r := t.fr
  rw [(w_free p).1,card_singleton] at r
  apply (worst_gt _ _).mpr
  refine ⟨_,local_intro t ?_,by omega⟩
  intro n u y' l reach e
  by_contra f
  have b := free_r.mpr f
  rw [(w_free p).2,mem_singleton] at b
  subst y'
  have h := late hc (fun q => a.shut (ok q)) v p reach
  rcases u with u|u|u <;> simp [y,graph,height] at e h
  omega

theorem hardness (a : Data) (d : ℕ) :
    (↑(d+3) : ℕ∞) < worst (a.graph d) ↔ Square a.A a.p := by
  constructor
  · intro l
    obtain ⟨M,v,c⟩ := (worst_gt _ _).mp l
    exact extract v (by omega)
  · rintro ⟨I,J,i,j,g⟩
    exact a.liftCost d i j (c := 1) le_rfl (fun _ => g)

theorem dichotomy (a : Data) (d : ℕ) :
    (Square a.A a.p → worst (a.graph d) = ↑(d+4) ∧
       beta (a.graph d) (d+3)+1 = Fintype.card (a.L d)) ∧
    (¬ Square a.A a.p → worst (a.graph d) = ↑(d+3) ∧
       beta (a.graph d) (d+3) = Fintype.card (a.L d)) := by
  have e := (threshold (a.perfect d) (d+3)).trans (a.hardness d)
  obtain ⟨M,v,c⟩ := minimum (a.graph d) (d+3)
  constructor
  · intro h
    have b := forced v (by rw [c]; exact e.mpr h)
    refine ⟨le_antisymm ?_ (succ_le_enat ((a.hardness d).mpr h)),c ▸ b.2.2⟩
    rw [← not_lt,worst_gt]
    rintro ⟨W,u,q⟩
    have w := a.wide
    have l := u.expand (a.surplus d) (by omega) le_rfl
    have t := card_le_univ (reached (a.graph d) W (d+3+1))
    rw [a.order] at t
    rw [Nat.sub_add_cancel (by omega),show d+4 = (d+3)+1 from rfl,Nat.succ_mul] at l
    omega
  · intro h
    have b := mt e.mp h
    have r := v.1.fr
    refine ⟨le_antisymm (le_of_not_gt (mt (a.hardness d).mp h)) ?_,by omega⟩
    obtain ⟨I,_,i⟩ := exists_subset_card_eq (show a.p ≤ (univ : Finset (Fin a.h)).card by
      simpa using a.fit)
    exact succ_le_enat (a.liftCost d i i (c := 0) (by omega) (by intro h; omega))

/-- Select the slack from the desired deficit and the residue of the side size.
    The parameter d counts the k − 3 prefix blocks. -/
theorem everyResidue (a : Data) (d δ ρ : ℕ) (hr : ρ < d+3) :
    ∃ e : ℕ, let u := { a with e := e }
             let n := Fintype.card (u.L d)
             n % (d+3) = ρ ∧ (n-1)/(d+3)-1 = u.s-1 + δ ∧
             Surplus (u.graph d) (u.s-1) ∧ ¬ Surplus (u.graph d) u.s ∧
             ((↑(d+3) : ℕ∞) < worst (u.graph d) ↔ Square a.A a.p) := by
  obtain ⟨j,h,l⟩ : ∃ j, j < d+3 ∧ (1+j)%(d+3) = ρ := by
    cases ρ with
    | zero => exact ⟨d+2,by omega,by rw [show 1+(d+2) = d+3 by omega,Nat.mod_self]⟩
    | succ r => exact ⟨r,by omega,by rw [Nat.add_comm,Nat.mod_eq_of_lt hr]⟩
  let u := { a with e := (d+3)*δ+j }
  have w := u.wide
  have q := deficit (d+3) u.s δ j h (by omega)
  have sz : Fintype.card (u.L d) = (d+3)*u.s+1+((d+3)*δ+j) := u.order d
  refine ⟨u.e,?_,?_,u.surplus d,u.tight d,u.hardness d⟩
  · change Fintype.card (u.L d) % (d+3) = ρ
    rw [sz]; exact q.2.trans l
  · change (Fintype.card (u.L d)-1)/(d+3)-1 = u.s-1+δ
    rw [sz]; exact q.1

end Data
end Wall
end Matching
