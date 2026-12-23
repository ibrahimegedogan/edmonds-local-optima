module
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.ENat.Basic
public import Mathlib.Tactic.Tauto

/-! Bipartite graphs have distinct finite types of rows and columns.
Paths count forward arcs. The reverse of each matched edge costs zero. -/
@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
variable {L R : Type}

abbrev Graph (L R : Type) := L → R → Prop
abbrev Edges (L R : Type) := Finset (L × R)
def rows (M : Edges L R) := M.image Prod.fst
def cols (M : Edges L R) := M.image Prod.snd
def symDiff (M N : Edges L R) := (M \ N) ∪ (N \ M)

variable {G : Graph L R} {M N P : Edges L R} {x z : L} {y b : R} {k d : ℕ}

@[simp] theorem mem_rows : x ∈ rows M ↔ ∃ y, (x,y) ∈ M := by
  simp [rows, mem_image]
@[simp] theorem mem_cols : y ∈ cols M ↔ ∃ x, (x,y) ∈ M := by
  simp [cols, mem_image]
theorem row (h : (x,y) ∈ M) : x ∈ rows M := mem_rows.mpr ⟨_, h⟩
theorem col (h : (x,y) ∈ M) : y ∈ cols M := mem_cols.mpr ⟨_, h⟩

structure Valid (G : Graph L R) (M : Edges L R) : Prop where
  edge : ∀ ⦃i j⦄, (i,j) ∈ M → G i j
  left : ∀ ⦃i a b⦄, (i,a) ∈ M → (i,b) ∈ M → a = b
  right : ∀ ⦃j a b⦄, (a,j) ∈ M → (b,j) ∈ M → a = b

theorem empty_valid (G : Graph L R) : Valid G ∅ := by constructor <;> simp
theorem Valid.sub (h : Valid G M) (u : N ⊆ M) : Valid G N :=
  ⟨fun _ _ e => h.edge (u e), fun _ _ _ a b => h.left (u a) (u b),
   fun _ _ _ a b => h.right (u a) (u b)⟩

theorem Valid.nr (h : Valid G M) : (rows M).card = M.card := by
  apply card_image_iff.mpr
  rintro ⟨i,j⟩ a ⟨z,b⟩ c (rfl : i = z)
  exact Prod.ext rfl (h.left a c)
theorem Valid.nc (h : Valid G M) : (cols M).card = M.card := by
  apply card_image_iff.mpr
  rintro ⟨i,j⟩ a ⟨z,b⟩ c (rfl : j = b)
  exact Prod.ext (h.right a c) rfl
theorem Valid.join (h : Valid G M) (v : Valid G N)
    (l : ∀ i ∈ rows M, i ∉ rows N) (r : ∀ j ∈ cols M, j ∉ cols N) : Valid G (M ∪ N) := by
  constructor
  · intro i j a
    exact (mem_union.mp a).elim (fun p => h.edge p) (fun p => v.edge p)
  · intro i a b u w
    rcases mem_union.mp u with u|u <;> rcases mem_union.mp w with w|w
    · exact h.left u w
    · exact (l _ (row u) (row w)).elim
    · exact (l _ (row w) (row u)).elim
    · exact v.left u w
  · intro i a b u w
    rcases mem_union.mp u with u|u <;> rcases mem_union.mp w with w|w
    · exact h.right u w
    · exact (r _ (col u) (col w)).elim
    · exact (r _ (col w) (col u)).elim
    · exact v.right u w

theorem one (e : G x y) : Valid G {(x,y)} := by
  constructor <;> simp_all

theorem Valid.add (v : Valid G M) (e : G x y) (l : x ∉ rows M) (r : y ∉ cols M) :
    Valid G (insert (x,y) M) := by
  rw [← singleton_union]
  exact (one e).join v (by simpa [rows] using l) (by simpa [cols] using r)

/-- A walk from row to column. The last index records the forward edges as a set.
Repeats are allowed here, so the set can be smaller than the step count. -/
inductive Walk (G : Graph L R) (M : Edges L R) : L → R → ℕ → Edges L R → Prop
| last {i j} : G i j → Walk G M i j 1 {(i,j)}
| step {i j b z n P} : G i b → (z,b) ∈ M → Walk G M z j n P →
    Walk G M i j (n+1) (insert (i,b) P)

/-- No repeated vertex on either side, and every forward edge is new. -/
def Simple (G : Graph L R) (M : Edges L R) (x : L) (y : R) (d : ℕ) (P : Edges L R) :=
  Walk G M x y d P ∧ Valid G P ∧ P.card = d ∧ Disjoint P M

def Aug (G : Graph L R) (M : Edges L R) (x : L) (y : R) (d : ℕ) (P : Edges L R) :=
  x ∉ rows M ∧ y ∉ cols M ∧ Simple G M x y d P

def Short (G : Graph L R) (M : Edges L R) (k : ℕ) :=
  ∃ x y d P, d ≤ k ∧ Aug G M x y d P
def Local (G : Graph L R) (M : Edges L R) (k : ℕ) := Valid G M ∧ ¬ Short G M k
def Replace (G : Graph L R) (M : Edges L R) (k : ℕ) :=
  Valid G M ∧ ¬ ∃ N, Valid G N ∧ N.card = M.card + 1 ∧ (N \ M).card ≤ k
def Remove (G : Graph L R) (M : Edges L R) (k : ℕ) :=
  Valid G M ∧ ¬ ∃ N, Valid G N ∧ M.card < N.card ∧ (M \ N).card ≤ k - 1

theorem Walk.start (w : Walk G M x y d P) : x ∈ rows P := by
  cases w with
  | last e => exact row (mem_singleton_self _)
  | step e a w => exact row (mem_insert_self _ _)

theorem Walk.suffix (w : Walk G M x y d P) (hz : z ∈ rows P) :
    ∃ m Q, m ≤ d ∧ Walk G M z y m Q := by
  induction w with
  | last e =>
    simp [rows] at hz
    subst z
    exact ⟨_,_,le_rfl,.last e⟩
  | step e a w ih =>
    rw [rows, image_insert, mem_insert] at hz
    rcases hz with rfl|hz
    · exact ⟨_,_,le_rfl,.step e a w⟩
    · obtain ⟨m,Q,h,v⟩ := ih hz
      exact ⟨m,Q,by omega,v⟩

theorem Walk.next (w : Walk G M x y d P) (hb : b ∈ cols P) (ne : b ≠ y) :
    ∃ i ∈ rows P, (i,b) ∈ M := by
  induction w with
  | last e => simp [cols, ne] at hb
  | step e a w ih =>
    rw [cols, image_insert, mem_insert] at hb
    rw [rows, image_insert]
    rcases hb with rfl|hb
    · exact ⟨_,mem_insert_of_mem w.start,a⟩
    · obtain ⟨i,hi,p⟩ := ih hb ne
      exact ⟨i,mem_insert_of_mem hi,p⟩

theorem Walk.prev (w : Walk G M x y d P) (hz : z ∈ rows P) (ne : z ≠ x) :
    ∃ j ∈ cols P, (z,j) ∈ M := by
  induction w with
  | last e => simp [rows,ne] at hz
  | @step i j b u n Q e a w ih =>
    rw [rows, image_insert, mem_insert] at hz
    rw [cols, image_insert]
    by_cases h : z = u
    · subst z
      exact ⟨b,mem_insert_self _ _,a⟩
    obtain ⟨t,ht,p⟩ := ih (hz.resolve_left ne) h
    exact ⟨t,mem_insert_of_mem ht,p⟩

def Best (G : Graph L R) (M : Edges L R) (x : L) (y : R) (d : ℕ) :=
  ∀ ⦃m Q⦄, Walk G M x y m Q → d ≤ m

theorem Walk.minimal (w : Walk G M x y d P) (v : Valid G M) (fy : y ∉ cols M)
    (best : Best G M x y d) :
    Simple G M x y d P ∧ ∀ b, (x,b) ∈ M → b ∉ cols P := by
  induction w with
  | @last i j e =>
    refine ⟨⟨.last e,one e,card_singleton _,?_⟩,?_⟩
    · exact disjoint_singleton_left.mpr fun h => fy (col h)
    · intro b h hb
      simp [cols] at hb
      subst b
      exact fy (col h)
  | @step i j c u n Q e a w ih =>
    have h : i ∉ rows Q := by
      intro hi
      obtain ⟨m,T,le,p⟩ := w.suffix hi
      have := best p
      omega
    obtain ⟨⟨_,vq,size,dj⟩,avoid⟩ := ih fy (by
      intro m T p
      exact Nat.le_of_succ_le_succ (best (.step e a p)))
    have nu : i ≠ u := fun eq => h (eq.symm ▸ w.start)
    refine ⟨⟨.step e a w,vq.add e h (avoid c a),?_,?_⟩,?_⟩
    · rw [card_insert_of_notMem (fun he => h (row he)),size]
    · exact disjoint_insert_left.mpr ⟨fun f => nu (v.right f a),dj⟩
    · intro b f hb
      rw [cols,image_insert,mem_insert] at hb
      rcases hb with rfl|hb
      · exact nu (v.right f a)
      obtain ⟨l,hl,g⟩ := w.next hb (fun eq => fy (eq ▸ col f))
      exact h (v.right g f ▸ hl)

theorem short_walk (v : Valid G M) (fx : x ∉ rows M) (fy : y ∉ cols M)
    (w : Walk G M x y d P) (le : d ≤ k) : Short G M k := by
  have ex : ∃ n, ∃ Q, Walk G M x y n Q := ⟨_,_,w⟩
  obtain ⟨Q,p⟩ := Nat.find_spec ex
  exact ⟨_,_,_,_,le_trans (Nat.find_min' ex ⟨_,w⟩) le,fx,fy,
    (p.minimal v fy (fun _ T t => Nat.find_min' ex ⟨T,t⟩)).1⟩

def flip (M P : Edges L R) := (M.filter fun e => e.1 ∉ rows P) ∪ P

theorem flip_spec (v : Valid G M) (a : Aug G M x y d P) :
    Valid G (flip M P) ∧ (flip M P).card = M.card + 1 ∧ (flip M P \ M) = P := by
  obtain ⟨fx,fy,w,vp,cp,dj⟩ := a
  let T := M.filter fun e => e.1 ∉ rows P
  have tv : Valid G T := v.sub (filter_subset _ _)
  have mt {i j} (h : (i,j) ∈ T) : (i,j) ∈ M ∧ i ∉ rows P := mem_filter.mp h
  have l : ∀ i ∈ rows T, i ∉ rows P := by
    intro i hi
    obtain ⟨j,h⟩ := mem_rows.mp hi
    exact (mt h).2
  have r : ∀ j ∈ cols T, j ∉ cols P := by
    intro j hj p
    obtain ⟨i,h⟩ := mem_cols.mp hj
    obtain ⟨t,ht,b⟩ := w.next p (fun eq => fy (eq ▸ col (mt h).1))
    exact (mt h).2 (v.right b (mt h).1 ▸ ht)
  have u := tv.join vp l r
  refine ⟨u,?_,?_⟩
  · have eq : rows (flip M P) = insert x (rows M) := by
      ext i
      constructor
      · intro hi
        obtain ⟨j,h⟩ := mem_rows.mp hi
        rcases mem_union.mp h with f|f
        · exact mem_insert_of_mem (row (mt f).1)
        by_cases hix : i = x
        · exact mem_insert.mpr (.inl hix)
        obtain ⟨b,_,hb⟩ := w.prev (row f) hix
        exact mem_insert_of_mem (row hb)
      · intro hi
        have sub : rows P ⊆ rows (flip M P) := image_mono Prod.fst subset_union_right
        rcases mem_insert.mp hi with rfl|hi
        · exact sub w.start
        by_cases f : i ∈ rows P
        · exact sub f
        obtain ⟨b,h⟩ := mem_rows.mp hi
        exact row (y := b) (mem_union_left _ (mem_filter.mpr ⟨h,f⟩))
    change (T ∪ P).card = _
    rw [← u.nr, show rows (T ∪ P) = _ from eq,card_insert_of_notMem fx,v.nr]
  · ext p
    simp only [flip,mem_sdiff,mem_union,mem_filter]
    exact ⟨fun h => h.1.resolve_left (fun z => h.2 z.1),
      fun h => ⟨.inr h,disjoint_left.mp dj h⟩⟩

/-- Cumulative directed search. The index bounds the number of forward steps. -/
inductive Reach (G : Graph L R) (M : Edges L R) : ℕ → L → Prop
| free {n i} : i ∉ rows M → Reach G M n i
| step {n i j u} : Reach G M n i → G i j → (u,j) ∈ M → Reach G M (n+1) u

theorem Reach.mono (h : Reach G M d x) (le : d ≤ k) : Reach G M k x := by
  induction h generalizing k with
  | free f => exact .free f
  | step h e a ih =>
    cases k with
    | zero => omega
    | succ k => exact .step (ih (by omega)) e a

theorem Reach.finish (h : Reach G M k x) (v : Valid G M) (w : Walk G M x y d P)
    (fy : y ∉ cols M) : Short G M (k+d) := by
  induction h generalizing d P with
  | free f => exact short_walk v f fy w (by omega)
  | @step n i j u h e a ih =>
    rw [show n+1+d=n+(d+1) by omega]
    exact ih (.step e a w)

theorem Reach.hit (h : Reach G M k x) (v : Valid G M) (e : G x y)
    (fy : y ∉ cols M) : Short G M (k+1) := h.finish v (.last e) fy

theorem Short.mono (h : Short G M d) (le : d ≤ k) : Short G M k := by
  obtain ⟨x,y,m,P,r,a⟩ := h
  exact ⟨x,y,m,P,r.trans le,a⟩

theorem short_iff (v : Valid G M) : Short G M (k+1) ↔
    ∃ x y, Reach G M k x ∧ G x y ∧ y ∉ cols M := by
  refine ⟨?_,fun ⟨_,_,h,e,f⟩ => h.hit v e f⟩
  rintro ⟨x,y,d,P,le,fx,fy,s⟩
  have w := s.1
  clear s
  suffices ∀ n, Reach G M n x → n+d ≤ k+1 → ∃ u, Reach G M k u ∧ G u y by
    obtain ⟨u,h,e⟩ := this 0 (.free fx) (by omega)
    exact ⟨_,_,h,e,fy⟩
  clear le fx fy
  induction w with
  | last e =>
    intro n r l
    exact ⟨_,r.mono (by omega),e⟩
  | step e a w ih =>
    intro n r l
    exact ih _ (.step r e a) (by omega)

theorem no_zero (G : Graph L R) (M : Edges L R) : ¬ Short G M 0 := by
  rintro ⟨_,_,_,_,h,_,_,w,_⟩
  cases w <;> omega

theorem Local.cover (a : Local G M k) (r : Reach G M d x) (e : G x y)
    (lt : d < k) : ∃ u, (u,y) ∈ M ∧ Reach G M (d+1) u := by
  by_cases c : y ∈ cols M
  · obtain ⟨u,p⟩ := mem_cols.mp c
    exact ⟨_,p,.step r e p⟩
  exact (a.2 ((r.hit a.1 e c).mono lt)).elim

variable [Fintype L] [Fintype R]
def freeL (M : Edges L R) := univ \ rows M
def freeR (M : Edges L R) := univ \ cols M
def Perfect (M : Edges L R) := rows M = univ ∧ cols M = univ
def HasPerfect (G : Graph L R) := ∃ M, Valid G M ∧ Perfect M

omit [Fintype R] in
theorem Valid.fr (v : Valid G M) : (freeL M).card + M.card = Fintype.card L := by
  simpa [freeL,v.nr] using card_sdiff_add_card_eq_card (subset_univ (rows M))
omit [Fintype L] in
theorem Valid.fc (v : Valid G M) : (freeR M).card + M.card = Fintype.card R := by
  simpa [freeR,v.nc] using card_sdiff_add_card_eq_card (subset_univ (cols M))

section Cuts
omit [Fintype L] [Fintype R]
def frontier (G : Graph L R) (M : Edges L R) (i : ℕ) :=
  M.filter (fun e => Reach G M i e.1)
def paid (G : Graph L R) (M N : Edges L R) (i : ℕ) :=
  (N \ M).filter fun e => e.2 ∈ cols (frontier G M i)
def crossing (G : Graph L R) (M N : Edges L R) (i : ℕ) :=
  N.filter fun e => Reach G M i e.1 ∧ e.2 ∉ cols (frontier G M i)

theorem Valid.cut (v : Valid G M) (u : Valid G N) (i : ℕ) :
    N.card ≤ M.card + (crossing G M N i).card := by
  let A := M.filter fun e => ¬ Reach G M i e.1
  let B := frontier G M i
  let C := N.filter fun e => ¬ Reach G M i e.1
  let D := N.filter fun e => Reach G M i e.1
  let F := D.filter fun e => e.2 ∈ cols B
  have vr := (v.sub (show A ⊆ M from filter_subset _ _)).nr
  have vc := (v.sub (show B ⊆ M from filter_subset _ _)).nc
  have cr := (u.sub (show C ⊆ N from filter_subset _ _)).nr
  have fc := (u.sub (show F ⊆ N from (filter_subset _ _).trans (filter_subset _ _))).nc
  have r : rows C ⊆ rows A := by
    intro x hx
    obtain ⟨y,h⟩ := mem_rows.mp hx
    have p : ¬ Reach G M i x := (mem_filter.mp h).2
    have m : x ∈ rows M := by_contra fun a => p (.free a)
    obtain ⟨b,e⟩ := mem_rows.mp m
    exact row (y := b) (mem_filter.mpr ⟨e,p⟩)
  have c : cols F ⊆ cols B := by
    intro y hy
    obtain ⟨x,h⟩ := mem_cols.mp hy
    exact (mem_filter.mp h).2
  have a := card_le_card r
  have b := card_le_card c
  have ab : B.card + A.card = M.card :=
    card_filter_add_card_filter_not (s := M) (fun e => Reach G M i e.1)
  have cd : D.card + C.card = N.card :=
    card_filter_add_card_filter_not (s := N) (fun e => Reach G M i e.1)
  have fd : F.card + (crossing G M N i).card = D.card := by
    simpa only [F,D,crossing,B,filter_filter] using
      (card_filter_add_card_filter_not (s := D) (fun e => e.2 ∈ cols B))
  omega

theorem paid_step (a : Local G M k) (i : ℕ) (lt : i < k) (u : Valid G N) :
    (paid G M N i).card + (crossing G M N i).card ≤ (paid G M N (i+1)).card := by
  have dj : Disjoint (paid G M N i) (crossing G M N i) :=
    disjoint_left.mpr fun _ h g => (mem_filter.mp g).2.2 (mem_filter.mp h).2
  rw [← card_union_of_disjoint dj]
  apply card_le_card
  rintro ⟨x,y⟩ h
  rcases mem_union.mp h with h|h
  · obtain ⟨e,c⟩ := mem_filter.mp h
    obtain ⟨z,p⟩ := mem_cols.mp c
    obtain ⟨f,r⟩ := mem_filter.mp p
    exact mem_filter.mpr ⟨e,col (x := z) (mem_filter.mpr ⟨f,Reach.mono r (by omega)⟩)⟩
  · obtain ⟨e,r,t⟩ := mem_filter.mp h
    obtain ⟨z,f,b⟩ := a.cover r (u.edge e) lt
    have ne : (x,y) ∉ M := fun m => t (col (x := x) (mem_filter.mpr ⟨m,r⟩))
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨e,ne⟩,col (x := z) (mem_filter.mpr ⟨f,b⟩)⟩

/-- Each failed search round, and the next cut, charge distinct new edges. -/
theorem Local.charge (a : Local G M k) (u : Valid G N) :
    (k+1) * (N.card - M.card) ≤ (N \ M).card := by
  have h : ∀ i, i ≤ k → i * (N.card - M.card) ≤ (paid G M N i).card := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro le
      have p := ih (by omega)
      have z := paid_step a i le u
      have b := a.1.cut u i
      rw [Nat.succ_mul]
      omega
  have dj : Disjoint (paid G M N k) (crossing G M N k) :=
    disjoint_left.mpr fun _ h g => (mem_filter.mp g).2.2 (mem_filter.mp h).2
  have sub : paid G M N k ∪ crossing G M N k ⊆ N \ M := by
    rintro ⟨x,y⟩ h'
    rcases mem_union.mp h' with p|p
    · exact (mem_filter.mp p).1
    obtain ⟨e,r,t⟩ := mem_filter.mp p
    exact mem_sdiff.mpr ⟨e,fun m => t (col (x := x) (mem_filter.mpr ⟨m,r⟩))⟩
  have c := card_le_card sub
  rw [card_union_of_disjoint dj] at c
  have p := h k le_rfl
  have z := a.1.cut u k
  rw [Nat.succ_mul]
  omega

theorem replacement_iff : Replace G M k ↔ Local G M k := by
  constructor
  · rintro ⟨v,no⟩
    refine ⟨v,?_⟩
    rintro ⟨x,y,d,P,le,a⟩
    obtain ⟨b,c,h⟩ := flip_spec v a
    exact no ⟨_,b,c,by rw [h,a.2.2.2.2.1]; exact le⟩
  · intro h
    refine ⟨h.1,?_⟩
    rintro ⟨N,u,eq,le⟩
    have t := h.charge u
    rw [eq,Nat.add_sub_cancel_left,Nat.mul_one] at t
    omega

theorem diff_count (M N : Edges L R) :
    (N \ M).card + M.card = (M \ N).card + N.card := by
  have a := card_sdiff_add_card_inter M N
  have b := card_sdiff_add_card_inter N M
  rw [inter_comm] at b
  omega

theorem removal_iff (hk : 1 ≤ k) : Remove G M k ↔ Local G M k := by
  constructor
  · rintro ⟨v,no⟩
    apply replacement_iff.mp
    refine ⟨v,?_⟩
    rintro ⟨N,u,eq,le⟩
    have := diff_count M N
    exact no ⟨_,u,by omega,by omega⟩
  · intro h
    refine ⟨h.1,?_⟩
    rintro ⟨N,u,lt,le⟩
    have t := h.charge u
    rw [Nat.succ_mul] at t
    have b : k * 1 ≤ k * (N.card - M.card) := Nat.mul_le_mul_left _ (by omega)
    have := diff_count M N
    omega

end Cuts

/-- Shortest directed distance, in forward steps, with infinity for failure. -/
def ell (G : Graph L R) (M : Edges L R) : ℕ∞ :=
  if h : ∃ n, Short G M n then ↑(Nat.find h) else ⊤

omit [Fintype L] [Fintype R] in
theorem ell_le : ell G M ≤ k ↔ Short G M k := by
  unfold ell
  split
  · rename_i h
    rw [ENat.natCast_le_natCast]
    exact ⟨(Nat.find_spec h).mono,fun s => Nat.find_min' h s⟩
  · rename_i h
    exact iff_of_false (not_le.mpr (ENat.natCast_lt_top _)) (fun z => h ⟨_,z⟩)

omit [Fintype L] [Fintype R] in
theorem local_iff : Local G M k ↔ Valid G M ∧ (k : ℕ∞) < ell G M := by
  rw [← not_le,ell_le]; rfl

def family (p : Edges L R → Prop) : Finset (Edges L R) := univ.filter p
def nu (G : Graph L R) : ℕ := (family (Valid G)).sup card
theorem hasLocal (G : Graph L R) (k : ℕ) : ∃ n, ∃ M, Local G M k ∧ M.card = n := by
    obtain ⟨M,h,b⟩ := exists_max_image (family (Valid G)) card
      ⟨∅,mem_filter.mpr ⟨mem_univ _,empty_valid G⟩⟩
    refine ⟨_,M,replacement_iff.mp ⟨(mem_filter.mp h).2,?_⟩,rfl⟩
    rintro ⟨N,v,c,_⟩
    have := b N (mem_filter.mpr ⟨mem_univ _,v⟩)
    omega
def beta (G : Graph L R) (k : ℕ) : ℕ := Nat.find (hasLocal G k)
def worst (G : Graph L R) : ℕ∞ :=
  (family (fun M => Valid G M ∧ M.card + 1 = Fintype.card L)).sup (ell G)

@[simp] theorem mem_family {p : Edges L R → Prop} : M ∈ family p ↔ p M := by simp [family]
theorem Valid.le (v : Valid G M) : M.card ≤ nu G :=
  le_sup (f := card) (mem_family.mpr v)
theorem maximum (G : Graph L R) : ∃ M, Valid G M ∧ M.card = nu G := by
  obtain ⟨M,h,b⟩ := exists_max_image (family (Valid G)) card
    ⟨∅,mem_family.mpr (empty_valid G)⟩
  have v := mem_family.mp h
  exact ⟨M,v, le_antisymm v.le (Finset.sup_le b)⟩

theorem minimum (G : Graph L R) (k : ℕ) : ∃ M, Local G M k ∧ M.card = beta G k := by
  unfold beta
  exact Nat.find_spec (hasLocal G k)
theorem Local.le (v : Local G M k) : beta G k ≤ M.card := by
  unfold beta
  exact Nat.find_min' (hasLocal G k) ⟨_,v,rfl⟩
theorem beta_le_nu (G : Graph L R) (k : ℕ) : beta G k ≤ nu G := by
  obtain ⟨M,v,h⟩ := minimum G k
  exact h ▸ v.1.le
theorem Valid.optimal (v : Valid G M) (h : M.card = nu G) (k : ℕ) : Local G M k := by
  apply replacement_iff.mp
  refine ⟨v,?_⟩
  rintro ⟨N,u,b,_⟩
  have := u.le
  omega
theorem Valid.ell_top (v : Valid G M) : ell G M = ⊤ ↔ M.card = nu G := by
  constructor
  · intro e
    obtain ⟨N,u,h⟩ := maximum G
    have l : Local G M N.card := local_iff.mpr ⟨v,e.symm ▸ ENat.natCast_lt_top _⟩
    have c := l.charge u
    have b := card_le_card (sdiff_subset (s := N) (t := M))
    by_contra ne
    have := v.le
    have m := Nat.mul_le_mul_left (N.card+1) (show 1 ≤ N.card-M.card by omega)
    omega
  · intro h
    unfold ell
    split
    · rename_i p
      obtain ⟨n,s⟩ := p
      exact ((v.optimal h n).2 s).elim
    · rfl
end Matching
