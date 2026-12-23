module
public import Reduced

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
variable {L R : Type} [Fintype L] [Fintype R]
variable {G : Graph L R} {M N : Edges L R} {j k d : ℕ}

namespace Layers.Frame
variable {O : Type} [Fintype O] {s i n : ℕ} {F : Frame O s}
variable {M : Edges (Row O d s) (Col O d s)} {N : Edges (Base O) (Base O)}

variable {I J : Finset O} {W : Edges O O}

def ordinary (F : Frame O s) : Graph O O := fun i j => ¬ F.miss i j
structure Design (F : Frame O s) (I J : Finset O) (W : Edges O O) : Prop where
  valid : Valid F.ordinary W
  complete : Perfect W
  toQ : pre W F.P = I
  fromP : post W F.P = J

theorem make_design (h : F.Hole I J) : ∃ W, F.Design I J W := by
  obtain ⟨il,jl,ci,cj⟩ := h
  have di : Disjoint I F.P := disjoint_left.mpr fun _ a b =>
    disjoint_left.mp F.apart b (il a)
  have dj : Disjoint F.P J := disjoint_left.mpr fun _ a b =>
    disjoint_left.mp F.apart a (jl b)
  obtain ⟨A,u⟩ := box (G := F.ordinary) ci fun i _ j hj m =>
    F.high_mem.mp (F.ph hj) (F.support m).2
  obtain ⟨B,v⟩ := box (G := F.ordinary) cj.symm fun i hi j _ m =>
    F.high_mem.mp (F.ph hi) (F.support m).1
  obtain ⟨D,g,ad,bd⟩ := u.combine v di dj
  let X := univ \ (I ∪ F.P)
  let Y := univ \ (F.P ∪ J)
  have xc := card_sdiff_add_card_eq_card (subset_univ (I ∪ F.P))
  have yc := card_sdiff_add_card_eq_card (subset_univ (F.P ∪ J))
  rw [card_union_of_disjoint di,card_univ,ci] at xc
  rw [card_union_of_disjoint dj,card_univ,cj] at yc
  have eq : X.card = Y.card := by unfold X Y; omega
  have t : X \ F.high ⊆ F.low \ I := by
    intro i hi
    simp [X] at hi
    simp [hi]
  have b : F.high \ F.P ⊆ Y ∩ F.high := by
    intro j hj
    obtain ⟨a,w⟩ := mem_sdiff.mp hj
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun m =>
      F.high_mem.mp a (jl ((mem_union.mp m).resolve_left w))⟩,a⟩
  have le : (X \ F.high).card ≤ (Y ∩ F.high).card := by
    have k := card_sdiff_add_card_eq_card il
    have l := card_sdiff_add_card_eq_card (show F.P ⊆ F.high from fun _ h => F.ph h)
    rw [high_size] at l
    have := card_le_card t
    have := card_le_card b
    omega
  obtain ⟨C,q⟩ := full_block (G := F.ordinary) eq le (by
    intro i _ j _ e m
    exact e.elim (fun hi => F.high_mem.mp hi (F.support m).1)
      (fun hj => F.high_mem.mp hj (F.support m).2))
  obtain ⟨W,w,sub,_⟩ := g.combine q (disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a)
    (disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a)
  have p : Perfect W := by
    constructor
    · rw [w.2.1]; ext i; simp only [mem_union,X,mem_sdiff,mem_univ];tauto
    · rw [w.2.2]; ext j; simp only [mem_union,Y,mem_sdiff,mem_univ];tauto
  refine ⟨W,w.1,p,?_,?_⟩
  · symm
    apply eq_of_subset_of_card_le
    · intro i hi
      rw [← u.2.1] at hi
      obtain ⟨j,e⟩ := mem_rows.mp hi
      exact mem_pre.mpr ⟨j,u.2.2 ▸ col e,sub (ad e)⟩
    · rw [w.1.pre_size (by rw [p.2]; exact subset_univ _),ci]
  · symm
    apply eq_of_subset_of_card_le
    · intro j hj
      rw [← v.2.2] at hj
      obtain ⟨i,e⟩ := mem_cols.mp hj
      exact mem_post.mpr ⟨i,v.2.1 ▸ row e,sub (bd e)⟩
    · rw [w.1.post_size (by rw [p.1]; exact subset_univ _),cj]

/-- Identity matching within each layer, plus the chosen ordinary edges. -/
def witness (W : Edges O O) (d s : ℕ) : Edges (Row O d s) (Col O d s) :=
  pairs fun u b => match u,b with
    | .inl (.inr i), .inl j => i = j
    | .inr i, .inr (.inr j) => (i,j) ∈ W
    | _,_ => False

theorem w_valid (v : Valid F.ordinary W) : Valid (F.graph d) (witness W d s) := by
  constructor
  · rintro ((x|i)|z) (b|y|j) e <;> simp [witness] at e
    · subst b; exact show i.1.val ≤ i.1.val+1 by omega
    · exact v.edge e
  · rintro ((x|i)|z) (b|y|j) (c|t|l) e f <;> simp [witness] at e f ⊢
    · exact e.symm.trans f
    · exact v.left e f
  · rintro (b|y|j) ((x|i)|z) ((u|a)|l) e f <;> simp [witness] at e f ⊢
    · exact e.trans f.symm
    · exact v.right e f

theorem w_free (p : Perfect W) :
    freeL (witness W d s) = {x O d s} ∧ freeR (witness W d s) = {y O d s} := by
  constructor
  · ext ((a|i)|z)
    · simp [witness,x]
    · have h : (Sum.inl (Sum.inr i),Sum.inl i) ∈ witness W d s := by simp [witness]
      rw [free_l]; exact iff_of_false (not_not.mpr (row h)) (by simp [x])
    · obtain ⟨j,h⟩ := mem_rows.mp (show z ∈ rows W by rw [p.1];simp)
      have e : (Sum.inr z,Sum.inr (Sum.inr j)) ∈ witness W d s := by simp [witness,h]
      rw [free_l]; exact iff_of_false (not_not.mpr (row e)) (by simp [x])
  · ext (b|a|j)
    · have h : (Sum.inl (Sum.inr b),Sum.inl b) ∈ witness W d s := by simp [witness]
      rw [free_r]; exact iff_of_false (not_not.mpr (col h)) (by simp [y])
    · simp [witness,y]
    · obtain ⟨z,h⟩ := mem_cols.mp (show j ∈ cols W by rw [p.2];simp)
      have e : (Sum.inr z,Sum.inr (Sum.inr j)) ∈ witness W d s := by simp [witness,h]
      rw [free_r]; exact iff_of_false (not_not.mpr (col e)) (by simp [y])

theorem w_near (v : Valid F.ordinary W) (p : Perfect W) :
    (witness W d s).card + 1 = Fintype.card (Row O d s) := by
  have e := (w_valid (d := d) v).fr
  rw [(w_free p).1,card_singleton,add_comm] at e
  exact e

/-- Search records an arbitrary directed walk, allowing cycles. Before any
ordinary row is reached, forward steps can increase the level by at most one. -/
theorem walk_lower (p : Perfect W) {u : Row O d s}
    (a : Reach (F.graph d) (witness W d s) n u) :
    match u with
    | .inl z => level z ≤ n
    | .inr i => d < n ∧ Reach F.reduced (trim (witness W d s)) (n-d) (.inr i) := by
  induction a with
  | @free n z f =>
    have b := free_l.mpr f
    rw [(w_free p).1,mem_singleton] at b
    subst z
    exact Nat.zero_le _
  | @step n r j i a e m ih =>
    rcases i with (x|t)|i <;> rcases j with b|y|j <;> simp [witness] at m
    · subst b
      change t.1.val + 1 ≤ n+1
      cases r with
      | inl z =>
        change level z ≤ n at ih
        exact Nat.succ_le_succ (le_trans e ih)
      | inr z =>
        have h : d < n := ih.1
        omega
    · have h : (Sum.inr i,Sum.inr (Sum.inr j)) ∈ witness W d s := by simp [witness,m]
      have b := in_trim.mpr h
      cases r with
      | inl z =>
        change level z ≤ n at ih
        have g : level z = d ∧ j ∈ F.P := e
        have q : root O ∉ rows (trim (witness W d s)) := by simp [root]
        have a : Reach F.reduced (trim (witness W d s)) 0 (root O) := .free q
        have r := a.step (show F.reduced (root O) (.inr j) from g.2) b
        exact ⟨by omega,r.mono (by omega)⟩
      | inr z =>
        have h' : d < n := ih.1
        have r := ih.2.step (show F.reduced (.inr z) (.inr j) from e) b
        exact ⟨by omega,r.mono (by omega)⟩

theorem lower (v : Valid F.ordinary W) (p : Perfect W)
    (h : Short (F.graph d) (witness W d s) n) :
    d < n ∧ Short F.reduced (trim (witness W d s)) (n-d) := by
  cases n with
  | zero => exact (no_zero _ _ h).elim
  | succ n =>
    obtain ⟨u,b,r,e,f⟩ := (short_iff (w_valid v)).mp h
    have eq := free_r.mpr f
    rw [(w_free p).2,mem_singleton] at eq
    subst b
    cases u with
    | inl u => exact False.elim e
    | inr i =>
      have g := walk_lower p r
      have t : d < n := g.1
      have fr : root O ∉ cols (trim (witness W d s)) := by
        intro c
        obtain ⟨z|j,m⟩ := mem_cols.mp c
        · exact trim_none m
        exact f (col (in_trim.mp m))
      have a := g.2.hit (trim_valid (w_valid v))
        (show F.reduced (.inr i) (root O) from e) fr
      exact ⟨by omega,a.mono (by omega)⟩

theorem w_run (v : Valid F.ordinary W) (p : Perfect W) :
    Local (F.graph d) (witness W d s) d ∧ Near (witness W d s) ∧ F.Cold (witness W d s) := by
  refine ⟨⟨w_valid v,fun h => (lt_irrefl _ (lower v p h).1)⟩,?_,?_⟩
  · have := w_near (d := d) v p
    unfold Near
    omega
  · intro i r
    exact lt_irrefl _ (walk_lower p r).1

theorem exact_cost (v : Valid F.ordinary W) (p : Perfect W) (d : ℕ) :
    ell (F.graph d) (witness W d s) = (d : ℕ∞) + ell F.reduced (trim (witness W d s)) := by
  obtain ⟨a,f,c⟩ := w_run (d := d) v p
  have h := universal_bound a.1 f
  have l := (lower v p h).2
  obtain ⟨n,en⟩ := ENat.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (ENat.natCast_lt_top _).ne (ell_le.mpr h))
  obtain ⟨m,em⟩ := ENat.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (ENat.natCast_lt_top _).ne (ell_le.mpr l))
  have lo := lower v p (ell_le.mp en.ge)
  have hi := ell_le.mpr (lift_short a f le_rfl c (ell_le.mp em.ge))
  have z := ENat.natCast_le_natCast.mp (em.le.trans (ell_le.mpr lo.2))
  have t := ENat.natCast_le_natCast.mp (en.le.trans hi)
  rw [← en,← em,← ENat.natCast_add,show n=d+m by omega]

theorem trim_free (v : Valid F.ordinary W) (p : Perfect W) (d : ℕ) :
    freeL (trim (witness W d s)) = {root O} ∧ freeR (trim (witness W d s)) = {root O} := by
  obtain ⟨a,f,c⟩ := w_run (d := d) v p
  obtain ⟨u,h⟩ := cold_trim a f le_rfl c
  exact ⟨u,by ext j; rw [h,(w_free p).2]; simp [y,root]⟩

theorem target_sets (a : F.Design I J W) (d : ℕ) :
    T F.reduced (trim (witness W d s)) (root O) = embedR Unit I ∧
    U F.reduced (trim (witness W d s)) (root O) = embedR Unit J := by
  constructor
  · rw [← a.toQ]
    ext (z|i)
    · simp [in_T]
    rw [in_T,er_mem,mem_pre]
    constructor
    · rintro ⟨b|j,h,e⟩
      · exact False.elim h
      exact ⟨j,h,by simpa [witness] using e⟩
    · rintro ⟨j,h,e⟩
      exact ⟨.inr j,h,by simp [witness,e]⟩
  · rw [← a.fromP]
    ext (z|j)
    · rw [in_U]
      exact iff_of_false (by rintro ⟨x|i,h,e⟩ <;> simp [witness] at e) er_no
    rw [in_U,er_mem,mem_post]
    constructor
    · rintro ⟨b|i,h,e⟩
      · exact False.elim h
      exact ⟨i,h,by simpa [witness] using e⟩
    · rintro ⟨i,h,e⟩
      exact ⟨.inr i,h,by simp [witness,e]⟩

theorem w_base (a : F.Design I J W) (h : F.Hole I J) (d : ℕ) :
    Local (F.graph d) (witness W d s) (d+2) := by
  refine ⟨w_valid a.valid,?_⟩
  intro t
  have u := (lower a.valid a.complete t).2
  rw [Nat.add_sub_self_left] at u
  obtain ⟨l,r⟩ := trim_free a.valid a.complete d
  obtain ⟨z,j,p,e,f⟩ := (short_iff (k := 1) (trim_valid (w_valid a.valid))).mp u
  have b := free_r.mpr f
  rw [r,mem_singleton] at b
  subst j
  rcases reach_succ.mp p with g|⟨x,t,q,m,w⟩
  · have y := free_l.mpr g
    rw [l,mem_singleton] at y
    subst z
    exact e
  have g := free_l.mpr (reach_zero.mp q)
  rw [l,mem_singleton] at g
  subst x
  have nh := (target_sets a d).1
  have b : z ∈ T F.reduced (trim (witness W d s)) (root O) :=
    in_T.mpr ⟨t,m,w⟩
  rw [nh] at b
  cases z with
  | inl => exact er_no b
  | inr i => exact disjoint_left.mp F.apart e (h.1 (er_mem.mp b))

theorem w_iff (a : F.Design I J W) (d : ℕ) :
    Local (F.graph d) (witness W d s) (d+3) ↔
      ∀ i ∈ I, ∀ j ∈ J, F.miss i j := by
  obtain ⟨l,r⟩ := trim_free a.valid a.complete d
  obtain ⟨u,f,c⟩ := w_run (d := d) a.valid a.complete
  have e := rectangle (trim_valid u.1) l r (by simp [root,reduced])
  rw [(target_sets a d).1,(target_sets a d).2] at e
  have eq : Local (F.graph d) (witness W d s) (d+3) ↔
      (3 : ℕ∞) < ell F.reduced (trim (witness W d s)) := by
    change _ ↔ (↑(3 : ℕ) : ℕ∞) < _
    rw [← not_le,ell_le]
    constructor
    · exact fun v t => v.2 ((lift_short u f le_rfl c t).mono (by omega))
    exact fun h => ⟨u.1,fun t => h ((lower a.valid a.complete t).2.mono (by omega))⟩
  rw [eq,e]
  constructor
  · exact fun h i hi j hj => not_not.mp (h _ (er_mem.mpr hi) _ (er_mem.mpr hj))
  · rintro h (z|i) hi (u|j) hj <;> simp only [er_no,er_mem] at hi hj
    exact fun g => g (h i hi j hj)

theorem base_worst (F : Frame O s) (d : ℕ) :
    (↑(d+3) : ℕ∞) ≤ worst (F.graph d) := by
  obtain ⟨I,b,e⟩ := exists_subset_card_eq F.small
  have h : F.Hole I I := ⟨b,b,e,e⟩
  obtain ⟨W,w⟩ := make_design h
  exact succ_le_enat ((worst_gt _ (d+2)).mpr
    ⟨_,w_base w h d,w_near w.valid w.complete⟩)

theorem local_sizes (v : Local (F.graph d) M (d+3)) :
    M.card + 1 = Fintype.card (Row O d s) ∨ M.card = Fintype.card (Row O d s) := by
  have r := v.1.fr
  have t : ¬ M.card + 2 ≤ Fintype.card (Row O d s) :=
    fun h => v.2 ((deficiency_two v.1 h).mono (by omega))
  omega

def contains (F : Frame O s) :=
  ∃ I J, F.Hole I J ∧ ∀ i ∈ I, ∀ j ∈ J, F.miss i j

theorem hardness (F : Frame O s) (d : ℕ) :
    (↑(d+3) : ℕ∞) < worst (F.graph d) ↔ F.contains := by
  rw [worst_gt]
  constructor
  · rintro ⟨M,v,b⟩
    exact extract v (by unfold Near;omega)
  · rintro ⟨I,J,h,e⟩
    obtain ⟨W,w⟩ := make_design h
    exact ⟨_,(w_iff w d).mpr e,w_near w.valid w.complete⟩

theorem dichotomy (F : Frame O s) (d : ℕ) :
    (F.contains →
      worst (F.graph d) = ↑(d+4) ∧ beta (F.graph d) (d+3) + 1 = Fintype.card (Row O d s)) ∧
    (¬ F.contains →
      worst (F.graph d) = ↑(d+3) ∧ beta (F.graph d) (d+3) = Fintype.card (Row O d s)) := by
  have e := (threshold (F.extendable d).1 (d+3)).trans (F.hardness d)
  obtain ⟨M,v,c⟩ := minimum (F.graph d) (d+3)
  have b := local_sizes v
  constructor
  · intro h
    have := e.mpr h
    exact ⟨le_antisymm (F.upper d) (succ_le_enat ((F.hardness d).mpr h)),by omega⟩
  · intro h
    have := mt e.mp h
    exact ⟨le_antisymm (le_of_not_gt (mt (F.hardness d).mp h)) (F.base_worst d),by omega⟩

end Layers.Frame
end Matching
