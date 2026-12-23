module
public import BColoring
public import Mathlib.Data.Finset.Prod

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
variable {L R : Type} [Fintype L] [Fintype R]
variable {G : Graph L R} {M N : Edges L R} {j k d : ℕ}

namespace Layers

/-- The arbitrary choice of high vertices on each side can be made the
same by separately renumbering the high rows and high columns. -/
structure Frame (O : Type) [Fintype O] (s : ℕ) where
  low : Finset O
  P : Finset O
  miss : Graph O O
  size : Fintype.card O = 2*low.card + s + 1
  apart : Disjoint P low
  support : ∀ ⦃x y⦄, miss x y → x ∈ low ∧ y ∈ low
  enough : s ≤ P.card
  small : P.card ≤ low.card
  wide : 2 ≤ s

abbrev Key (d s : ℕ) := Fin d × Fin s
abbrev Special (d s : ℕ) := Unit ⊕ Key d s
abbrev Row (O : Type) (d s : ℕ) := Special d s ⊕ O
abbrev Col (O : Type) (d s : ℕ) := Key d s ⊕ (Unit ⊕ O)
variable {O : Type} [Fintype O] {s i n : ℕ}

def level : Special d s → ℕ
  | .inl _ => 0
  | .inr z => z.1.val + 1
def x (O : Type) (d s : ℕ) : Row O d s := .inl (.inl ())
def y (O : Type) (d s : ℕ) : Col O d s := .inr (.inl ())
def C (O : Type) (d s i : ℕ) : Finset (Col O d s) :=
  embedL (Unit ⊕ O) ((first d i) ×ˢ (univ : Finset (Fin s)))
def X (O : Type) (d s i : ℕ) : Finset (Row O d s) :=
  embedL O ((univ : Finset Unit).disjSum ((first d i) ×ˢ (univ : Finset (Fin s))))

omit [Fintype O] in
@[simp] theorem Csize : (C O d s i).card = min d i * s := by simp [C]
omit [Fintype O] in
@[simp] theorem Xsize : (X O d s i).card = 1 + min d i * s := by simp [X]
omit [Fintype O] in
@[simp] theorem inC {z : Key d s} : Sum.inl z ∈ C O d s i ↔ z.1.val < i := by simp [C]
omit [Fintype O] in
@[simp] theorem notC {b : Unit ⊕ O} : Sum.inr b ∉ C O d s i := by simp [C]
omit [Fintype O] in
@[simp] theorem inX {z : Special d s} : Sum.inl z ∈ X O d s i ↔ level z ≤ i := by
  cases z <;> simp [X,level,Nat.succ_le_iff]
omit [Fintype O] in
@[simp] theorem notX {z : O} : Sum.inr z ∉ X O d s i := by simp [X]
theorem level_le (z : Special d s) : level z ≤ d := by
  cases z <;> simp [level]; omega
theorem level_zero {z : Special d s} : level z = 0 → z = .inl () := by
  cases z <;> simp [level]

theorem count_rows (O : Type) [Fintype O] (d s : ℕ) :
    Fintype.card (Row O d s) = 1 + d*s + Fintype.card O := by
  simp [Row,Special,Key]
theorem balanced (O : Type) [Fintype O] (d s : ℕ) :
    Fintype.card (Row O d s) = Fintype.card (Col O d s) := by
  simp [Row,Special,Key,Col]; omega

namespace Frame
variable (F : Frame O s)

def graph (d : ℕ) : Graph (Row O d s) (Col O d s)
  | .inl z,.inl b => b.1.val ≤ level z
  | .inl _,.inr (.inl _) => False
  | .inl z,.inr (.inr j) => level z = d ∧ j ∈ F.P
  | .inr _,.inl _ => True
  | .inr i,.inr (.inl _) => i ∈ F.P
  | .inr i,.inr (.inr j) => ¬ F.miss i j

def high := univ \ F.low
@[simp] theorem high_mem {i : O} : i ∈ F.high ↔ i ∉ F.low := by simp [high]
theorem high_size : F.high.card = F.low.card + s + 1 := by
  have a := card_sdiff_add_card_eq_card (subset_univ F.low)
  rw [card_univ,F.size] at a
  unfold high
  omega

theorem ph {i : O} (b : i ∈ F.P) : i ∈ F.high :=
  (high_mem _).mpr (disjoint_left.mp F.apart b)
theorem existsP : F.P.Nonempty := card_pos.mp (lt_of_lt_of_le
  (show 0 < s by have := F.wide; omega) F.enough)

def packCols (d : ℕ) (A : Finset O) : Finset (Col O d s) :=
  (univ : Finset (Key d s)).disjSum (embedR Unit A)
omit [Fintype O] in
@[simp] theorem packSize (A : Finset O) : (packCols (s := s) d A).card = d*s+A.card := by
  simp [packCols,Key]

theorem surplus (d : ℕ) : Surplus (F.graph d) (s-1) := by
  intro S ne
  have w := F.wide
  have e := F.enough
  have m := F.size
  rw [count_rows]
  by_cases has : ∃ i, Sum.inr i ∈ S
  · obtain ⟨u,hu⟩ := has
    by_cases big : ∃ i ∈ F.high, Sum.inr i ∈ S
    · obtain ⟨i,b,a⟩ := big
      have l : packCols (s := s) d univ ⊆ neighbors (F.graph d) S := by
        rintro (z|t|j) h
        · exact nb.mpr ⟨_,a,True.intro⟩
        · simp [packCols] at h
        · exact nb.mpr ⟨_,a,fun v => F.high_mem.mp b (F.support v).1⟩
      by_cases p : ∃ j ∈ F.P, Sum.inr j ∈ S
      · obtain ⟨j,t,r⟩ := p
        have all : neighbors (F.graph d) S = univ := by
          apply eq_univ_of_forall
          rintro (z|q|c)
          · exact l (by simp [packCols])
          · exact nb.mpr ⟨_,r,t⟩
          · exact l (by simp [packCols])
        rw [all,card_univ,← balanced,count_rows]
        exact min_le_left _ _
      · have dj : Disjoint S (embedR (Special d s) F.P) := by
          apply disjoint_left.mpr
          rintro (z|j) h q
          · exact er_no q
          exact p ⟨j,er_mem.mp q,h⟩
        have b := card_le_univ (S ∪ embedR (Special d s) F.P)
        rw [card_union_of_disjoint dj,er_size,count_rows] at b
        have c := card_le_card l
        rw [packSize,card_univ] at c
        omega
    · have a : S ⊆ (univ : Finset (Special d s)).disjSum F.low := by
        rintro (z|i) h
        · simp
        exact inr_mem_disjSum.mpr (by_contra fun p => big ⟨i,F.high_mem.mpr p,h⟩)
      have b : packCols (s := s) d F.high ⊆ neighbors (F.graph d) S := by
        rintro (z|t|j) h
        · exact nb.mpr ⟨_,hu,True.intro⟩
        · simp [packCols] at h
        · have c := er_mem.mp (inr_mem_disjSum.mp h)
          exact nb.mpr ⟨_,hu,fun v => F.high_mem.mp c (F.support v).2⟩
      have l := card_le_card a
      simp only [card_disjSum,card_univ,Special,Key,Fintype.card_sum,Fintype.card_prod,
        Fintype.card_unit,Fintype.card_fin] at l
      have t := card_le_card b
      rw [packSize,high_size] at t
      omega
  · have ne' : (lefts S).Nonempty := by
      obtain ⟨z|i,h⟩ := ne
      · exact ⟨z,in_lefts.mpr h⟩
      exact (has ⟨i,h⟩).elim
    obtain ⟨z,h,max⟩ := exists_max_image _ level ne'
    have a : S ⊆ X O d s (level z) := by
      rintro (b|j) f
      · exact inX.mpr (max _ (in_lefts.mpr f))
      exact (has ⟨_,f⟩).elim
    have l := card_le_card a
    rw [Xsize,min_eq_right (level_le z)] at l
    have hz := in_lefts.mp h
    rcases eq_or_lt_of_le (level_le z) with eq|lt
    · have b : packCols (s := s) d F.P ⊆ neighbors (F.graph d) S := by
        rintro (c|t|j) h
        · exact nb.mpr ⟨_,hz,show c.1.val ≤ level z by omega⟩
        · simp [packCols] at h
        · exact nb.mpr ⟨_,hz,⟨eq,er_mem.mp (inr_mem_disjSum.mp h)⟩⟩
      have b' := card_le_card b
      rw [packSize] at b'
      rw [eq] at l
      omega
    · have b : C O d s (level z+1) ⊆ neighbors (F.graph d) S := by
        rintro (c|j) f
        · exact nb.mpr ⟨_,hz,Nat.le_of_lt_succ (inC.mp f)⟩
        exact (notC f).elim
      have b' := card_le_card b
      rw [Csize,min_eq_right lt,Nat.succ_mul] at b'
      omega

theorem extendable (d : ℕ) :
    HasPerfect (F.graph d) ∧ ExtendsThrough (F.graph d) (s-1) :=
  ⟨(F.surplus d).perfect (balanced _ _ _),(F.surplus d).extend (balanced _ _ _)⟩

variable {F} {M : Edges (Row O d s) (Col O d s)}
def Cold (F : Frame O s) (M : Edges (Row O d s) (Col O d s)) :=
  ∀ i, ¬ Reach (F.graph d) M d (.inr i)
def Near (M : Edges (Row O d s) (Col O d s)) :=
  M.card < Fintype.card (Row O d s)

theorem access (v : Local (F.graph d) M k) (f : Near M) (l : d ≤ k) (b : Key d s) :
    ∃ u, Reach (F.graph d) M b.1.val u ∧ F.graph d u (.inl b) := by
  have e := v.expand (F.surplus d) f (show b.1.val ≤ k by omega)
  rw [show s-1+1 = s by have := F.wide; omega] at e
  by_contra! bad
  by_cases z : b.1.val = 0
  · obtain ⟨u,h⟩ := card_pos.mp (show 0 < (reached (F.graph d) M b.1.val).card by omega)
    apply bad _ (in_reached.mp h)
    cases u with
    | inl u => exact show b.1.val ≤ level u by omega
    | inr u => trivial
  have sub : reached (F.graph d) M b.1.val ⊆ X O d s (b.1.val-1) := by
    rintro (u|i) h
    · have t : ¬ b.1.val ≤ level u := bad _ (in_reached.mp h)
      exact inX.mpr (by omega)
    · exact (bad _ (in_reached.mp h) True.intro).elim
  have t := card_le_card sub
  rw [Xsize,min_eq_right (by omega)] at t
  have a : (b.1.val-1)*s + s = b.1.val*s := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,show b.1.val-1+1=b.1.val by omega]
  have := F.wide
  omega

theorem c_cover (v : Local (F.graph d) M k) (f : Near M) (l : d ≤ k) :
    C O d s d ⊆ cols M := by
  rintro (b|j) h
  · obtain ⟨_,r,e⟩ := access v f l b
    obtain ⟨_,p,_⟩ := v.cover r e (by omega)
    exact col p
  exact (notC h).elim

theorem c_mate (v : Local (F.graph d) M k) (f : Near M) (l : d ≤ k)
    {u : Row O d s} {b : Key d s} (m : (u,.inl b) ∈ M) :
    Reach (F.graph d) M (b.1.val+1) u := by
  obtain ⟨_,r,e⟩ := access v f l b
  exact .step r e m

theorem far_free (f : Near M) (v : Valid (F.graph d) M) :
    (freeR M).Nonempty := by
  have h := v.fc
  rw [← balanced] at h
  unfold Near at f
  exact card_pos.mp (by omega)

theorem cold_fill (v : Local (F.graph d) M k) (f : Near M) (l : d ≤ k) (c : F.Cold M) :
    M.card + 1 = Fintype.card (Row O d s) ∧
    freeL M ∪ pre M (C O d s d) = X O d s d := by
  have sub : freeL M ∪ pre M (C O d s d) ⊆ X O d s d := by
    rintro (u|i) h
    · exact inX.mpr (level_le _)
    rcases mem_union.mp h with a|a
    · exact (c i (.free (free_l.mp a))).elim
    obtain ⟨b|j,t,m⟩ := mem_pre.mp a
    · exact (c i ((c_mate v f l m).mono (by omega))).elim
    exact (notC t).elim
  have dj : Disjoint (freeL M) (pre M (C O d s d)) :=
    disjoint_left.mpr fun _ a b => free_l.mp a (pre_matched b)
  have b := card_le_card sub
  have size := v.1.pre_size (c_cover v f l)
  have e := card_union_of_disjoint dj
  rw [size,Csize] at e
  have h := v.1.fr
  have t := Xsize (O := O) (d := d) (s := s) (i := d)
  unfold Near at f
  exact ⟨by omega,eq_of_subset_of_card_le sub (by omega)⟩

theorem cold_special (v : Local (F.graph d) M k) (f : Near M) (l : d ≤ k) (c : F.Cold M)
    (u : Special d s) :
    Reach (F.graph d) M d (.inl u) ∧ ∀ j : Unit ⊕ O, (.inl u,.inr j) ∉ M := by
  have p := (cold_fill v f l c).2
  have a : Sum.inl u ∈ X O d s d := inX.mpr (level_le _)
  rw [← p] at a
  rcases mem_union.mp a with h|h
  · exact ⟨.free (free_l.mp h),fun _ m => free_l.mp h (row m)⟩
  obtain ⟨b|j,t,m⟩ := mem_pre.mp h
  · exact ⟨(c_mate v f l m).mono (by omega),fun _ g => by
      have := v.1.left m g
      contradiction⟩
  exact (notC t).elim

/-- At most s special rows can be matched to ordinary columns. -/
def lastRows (O : Type) [Fintype O] (d s : ℕ) : Finset (Row O d s) :=
  univ.filter fun z => ∃ u, z = Sum.inl u ∧ level u = d

theorem last_size (w : 2 ≤ s) : (lastRows O d s).card ≤ s := by
  by_cases e : d = 0
  · have sub : lastRows O d s ⊆ X O d s 0 := by
      intro i h
      obtain ⟨u,rfl,g⟩ := (mem_filter.mp h).2
      exact inX.mpr (by omega)
    have := card_le_card sub
    rw [Xsize,min_eq_right (Nat.zero_le _),Nat.zero_mul] at this
    omega
  have sub : lastRows O d s ⊆ X O d s d \ X O d s (d-1) := by
    intro i h
    obtain ⟨u,rfl,g⟩ := (mem_filter.mp h).2
    simp [g]; omega
  have t : X O d s (d-1) ⊆ X O d s d := by
    rintro (z|i) h
    · exact inX.mpr (level_le _)
    exact (notX h).elim
  have b := card_le_card sub
  have p := card_sdiff_add_card_eq_card t
  rw [Xsize,Xsize,min_self,min_eq_right (by omega)] at p
  have g : (d-1)*s+s = d*s := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,show d-1+1=d by omega]
  omega

theorem high_reach (v : Local (F.graph d) M k) {i : O}
    (a : Reach (F.graph d) M n (.inr i)) (l : n < k) :
    ∃ z ∈ F.high, Reach (F.graph d) M (n+1) (.inr z) := by
  let J := embedR (Key d s) (embedR Unit F.high)
  have h : ∀ j ∈ J, F.graph d (.inr i) j := by
    rintro (b|u|j) t <;> simp [J] at t
    exact fun m => t (F.support m).2
  have sub : J ⊆ cols M := by
    intro j t
    obtain ⟨_,p,_⟩ := v.cover a (h _ t) l
    exact col p
  have eq := v.1.pre_size sub
  simp only [J,er_size,high_size] at eq
  by_contra! bad
  have b : pre M J ⊆ lastRows O d s ∪ embedR (Special d s) F.low := by
    intro u hu
    obtain ⟨j,t,m⟩ := mem_pre.mp hu
    have r : Reach (F.graph d) M (n+1) u := .step a (h _ t) m
    cases u with
    | inl z =>
      rcases j with b|q|j <;> simp [J] at t
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,z,rfl,(v.1.edge m).1⟩)
    | inr z =>
      have g : z ∈ F.low := by_contra fun f => bad z (F.high_mem.mpr f) r
      exact mem_union_right _ (er_mem.mpr g)
  have c := (card_le_card b).trans (card_union_le _ _)
  rw [er_size] at c
  have t := last_size (O := O) (d := d) F.wide
  change (pre M J).card = _ at eq
  omega

theorem high_free (v : Local (F.graph d) M k) (f : Near M) (l : d ≤ k)
    {i : O} (b : i ∈ F.high) (a : Reach (F.graph d) M n (.inr i)) (lt : n < k) :
    freeR M = {y O d s} := by
  have sub : freeR M ⊆ {y O d s} := by
    rintro (t|q|j) h
    · exact (free_r.mp h (c_cover v f l (inC.mpr t.1.isLt))).elim
    · simp [y]
    · have e : F.graph d (.inr i) (.inr (.inr j)) := fun r => F.high_mem.mp b (F.support r).1
      exact (v.2 ((a.hit v.1 e (free_r.mp h)).mono lt)).elim
  exact eq_of_subset_of_card_le sub (by rw [card_singleton];exact card_pos.mpr (far_free f v.1))

theorem high_impossible (v : Local (F.graph d) M k) (f : Near M) (l : d < k)
    {i : O} (b : i ∈ F.high) (a : Reach (F.graph d) M n (.inr i)) (lt : n+1 < k) :
    False := by
  have fy : y O d s ∉ cols M := free_r.mp (by rw [high_free v f l.le b a (by omega)];simp)
  obtain ⟨z,h⟩ := F.existsP
  have r : Reach (F.graph d) M (k-1) (.inr z) := by
    by_cases q : Sum.inr z ∈ rows M
    · obtain ⟨t|u|j,m⟩ := mem_rows.mp q
      · exact (c_mate v f l.le m).mono (by omega)
      · exact (fy (col m)).elim
      · have e : F.graph d (.inr i) (.inr (.inr j)) := fun g => F.high_mem.mp b (F.support g).1
        exact (a.step e m).mono (by omega)
    exact .free q
  exact v.2 ((r.hit v.1 (y := y O d s) h fy).mono (by omega))

theorem one_ordinary (v : Valid (F.graph d) M) (f : Near M)
    (a : ∃ i, Reach (F.graph d) M d (.inr i)) :
    Short (F.graph d) M (d+3) ∧
      ((∃ j, Sum.inr (Sum.inr j) ∉ cols M) → Short (F.graph d) M (d+2)) := by
  obtain ⟨i,r⟩ := a
  constructor
  · by_contra h
    have u : Local (F.graph d) M (d+3) := ⟨v,h⟩
    obtain ⟨_,b,e⟩ := high_reach u r (by omega)
    exact high_impossible u f (by omega) b e (by omega)
  · rintro ⟨j,p⟩
    by_contra h
    have u : Local (F.graph d) M (d+2) := ⟨v,h⟩
    obtain ⟨_,b,e⟩ := high_reach u r (by omega)
    have c := high_free u f (by omega) b e (by omega)
    have l := free_r.mpr p
    rw [c] at l
    simp [y] at l

theorem deficiency_two (v : Valid (F.graph d) M)
    (b : M.card + 2 ≤ Fintype.card (Row O d s)) : Short (F.graph d) M (d+2) := by
  by_contra h
  have u : Local (F.graph d) M (d+2) := ⟨v,h⟩
  have f : Near M := by unfold Near; omega
  by_cases c : F.Cold M
  · have := (cold_fill u f (by omega) c).1
    omega
  unfold Cold at c
  push Not at c
  obtain ⟨_,a⟩ := c
  obtain ⟨_,q,e⟩ := high_reach u a (by omega)
  have l := v.fc
  rw [high_free u f (by omega) q e (by omega),card_singleton,← balanced] at l
  omega

theorem cold_of_long (v : Local (F.graph d) M (d+3)) (f : Near M) : F.Cold M :=
  fun i a => v.2 (one_ordinary v.1 f ⟨i,a⟩).1

theorem top_exists (d : ℕ) (hs : 2 ≤ s) : ∃ z : Special d s, level z = d := by
  cases d with
  | zero => exact ⟨.inl (),rfl⟩
  | succ d => exact ⟨.inr (⟨d,by omega⟩,⟨0,by omega⟩),rfl⟩

theorem top_exit (v : Local (F.graph d) M k) (f : Near M) (l : d ≤ k)
    (c : F.Cold M) {z : Special d s} (e : level z = d)
    (r : Reach (F.graph d) M n (.inl z)) (lt : n < k) :
    ∃ i, Reach (F.graph d) M (n+1) (.inr i) := by
  obtain ⟨j,h⟩ := F.existsP
  obtain ⟨u|i,m,a⟩ := v.cover r (show F.graph d (.inl z) (.inr (.inr j)) from ⟨e,h⟩) lt
  · exact ((cold_special v f l c u).2 _ m).elim
  exact ⟨i,a⟩

theorem y_free (v : Local (F.graph d) M (d+3)) (f : Near M) :
    freeR M = {y O d s} := by
  have c := cold_of_long v f
  obtain ⟨z,e⟩ := top_exists d F.wide
  obtain ⟨i,r⟩ := top_exit v f (by omega) c e (cold_special v f (by omega) c z).1 (by omega)
  obtain ⟨_,a,b⟩ := high_reach v r (by omega)
  exact high_free v f (by omega) a b (by omega)

theorem universal_bound (v : Valid (F.graph d) M) (f : Near M) :
    Short (F.graph d) M (d+4) := by
  by_contra h
  have a : Local (F.graph d) M (d+4) := ⟨v,h⟩
  have l : Local (F.graph d) M (d+3) := ⟨v,fun t => h (t.mono (by omega))⟩
  have c := cold_of_long l f
  obtain ⟨z,e⟩ := top_exists d F.wide
  obtain ⟨i,r⟩ := top_exit a f (by omega) c e (cold_special a f (by omega) c z).1 (by omega)
  obtain ⟨_,b,l⟩ := high_reach a r (by omega)
  exact high_impossible a f (by omega) b l (by omega)

theorem upper (F : Frame O s) (d : ℕ) :
    worst (F.graph d) ≤ (↑(d+4) : ℕ∞) := by
  rw [← not_lt,worst_gt]
  rintro ⟨M,v,t⟩
  exact v.2 (universal_bound v.1 (by unfold Near;omega))

theorem rise (v : Local (F.graph d) M (d+3)) (f : Near M)
    {u : Special d s} (a : Reach (F.graph d) M n (.inl u))
    (l : n < d) (h : level u < d) :
    ∃ z, level u < level z ∧ Reach (F.graph d) M (n+1) (.inl z) := by
  let I := C O d s (level u+1)
  have sub : I ⊆ cols M := by
    rintro (b|j) e
    · exact c_cover v f (by omega) (inC.mpr b.1.isLt)
    exact (notC e).elim
  have p := v.1.pre_size sub
  have size : I.card = (level u+1)*s := by rw [Csize,min_eq_right h]
  have c := cold_of_long v f
  by_contra! bad
  have b : freeL M ∪ pre M I ⊆ X O d s (level u) := by
    intro z t
    have r : Reach (F.graph d) M (n+1) z := by
      rcases mem_union.mp t with g|g
      · exact .free (free_l.mp g)
      obtain ⟨b|j,w,m⟩ := mem_pre.mp g
      · exact .step a (show F.graph d (.inl u) (.inl b) from Nat.le_of_lt_succ (inC.mp w)) m
      exact (notC w).elim
    cases z with
    | inl z => exact inX.mpr (le_of_not_gt (fun h => bad z h r))
    | inr z => exact (c z (r.mono l)).elim
  have dj : Disjoint (freeL M) (pre M I) :=
    disjoint_left.mpr fun _ a b => free_l.mp a (pre_matched b)
  have t := card_le_card b
  rw [card_union_of_disjoint dj,p,size,Nat.succ_mul,Xsize,min_eq_right h.le] at t
  have := F.wide
  omega

theorem slow {n : ℕ} (v : Local (F.graph d) M (d+3)) (f : Near M) {u : Special d s}
    (r : Reach (F.graph d) M n (.inl u)) : level u ≤ n := by
  by_contra! early
  rcases eq_or_lt_of_le (level_le u) with e|h
  · have c := cold_of_long v f
    obtain ⟨_,a⟩ := top_exit v f (by omega) c e r (by omega)
    obtain ⟨_,b,l⟩ := high_reach v a (by omega)
    exact high_impossible v f (by omega) b l (by omega)
  obtain ⟨z,l,a⟩ := rise v f r (by omega) h
  have := slow v f a
  omega
termination_by d - level u
decreasing_by omega

theorem x_free (v : Local (F.graph d) M (d+3)) (f : Near M) :
    freeL M = {x O d s} := by
  have sub : freeL M ⊆ {x O d s} := by
    rintro (u|i) h
    · have a := slow v f (u := u) (n := 0) (.free (free_l.mp h))
      rw [level_zero (by omega : level u = 0)]
      exact mem_singleton_self _
    exact (cold_of_long v f i (.free (free_l.mp h))).elim
  have t := v.1.fr
  unfold Near at f
  exact eq_of_subset_of_card_le sub (by rw [card_singleton];omega)

theorem prefix_fill (v : Local (F.graph d) M (d+3)) (f : Near M) (i : ℕ) :
    insert (x O d s) (pre M (C O d s i)) = X O d s i := by
  have sub : C O d s i ⊆ cols M := by
    rintro (b|j) a
    · exact c_cover v f (by omega) (inC.mpr b.1.isLt)
    exact (notC a).elim
  have fx : x O d s ∉ rows M := free_l.mp (by rw [x_free v f]; simp)
  apply eq_of_subset_of_card_le
  · intro z p
    rcases mem_insert.mp p with rfl|p
    · simp [x,level]
    obtain ⟨b|j,t,m⟩ := mem_pre.mp p
    · have r := c_mate v f (by omega) m
      cases z with
      | inl z => exact inX.mpr ((slow v f r).trans (inC.mp t))
      | inr z => exact (cold_of_long v f z (r.mono (by omega))).elim
    exact (notC t).elim
  · rw [card_insert_of_notMem (fun h => fx (pre_matched h)),v.1.pre_size sub,Xsize,Csize]
    omega

def Aligned (M : Edges (Row O d s) (Col O d s)) :=
  ∀ ⦃u b⦄, (u,Sum.inl b) ∈ M → ∃ z, u = Sum.inl z ∧ level z = b.1.val+1

theorem forcing (v : Local (F.graph d) M (d+3)) (f : Near M) :
    freeL M = {x O d s} ∧ freeR M = {y O d s} ∧ Aligned M := by
  refine ⟨x_free v f,y_free v f,?_⟩
  intro u b m
  have r := c_mate v f (by omega) m
  cases u with
  | inr i => exact (cold_of_long v f i (r.mono (by omega))).elim
  | inl z =>
    have a := slow v f r
    refine ⟨z,rfl,?_⟩
    by_contra e
    have h : Sum.inl z ∈ X O d s b.1.val := inX.mpr (by omega)
    rw [← prefix_fill v f] at h
    rcases mem_insert.mp h with hz|h
    · exact free_l.mp (by rw [x_free v f,hz]; simp) (row m)
    obtain ⟨c,t,g⟩ := mem_pre.mp h
    rw [v.1.left g m] at t
    exact (lt_irrefl _ (inC.mp t)).elim

end Frame
end Layers
end Matching
