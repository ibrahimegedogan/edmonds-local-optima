module
public import Consequences
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
namespace Guard

/-- An occurrence records the Boolean value that falsifies its literal. -/
structure Formula where
  X : Type
  J : Type
  O : Type
  fx : Fintype X
  fj : Fintype J
  fo : Fintype O
  var : O → X
  cl : O → J
  bad : O → Bool
  full : Function.Surjective cl
  some : Nonempty O

attribute [instance] Formula.fx Formula.fj Formula.fo
namespace Formula
variable (f : Formula)
def Sat := ∃ σ : f.X → Bool, ∀ j, ∃ o, f.cl o = j ∧ σ (f.var o) ≠ f.bad o
def Three := ∀ j, (univ.filter fun o => f.cl o = j).card ≤ 3
def Distinct := ∀ o p, f.cl o = f.cl p → f.var o = f.var p → o = p
def conflicts (i : f.X) (b : Bool) := univ.filter fun o => f.var o = i ∧ f.bad o = b
def Bounded := ∀ i, ∃ b, (f.conflicts i b).card ≤ 1 ∧ (f.conflicts i (!b)).card ≤ 2

def fillersL := Fintype.card f.O - (Fintype.card f.J + Fintype.card f.X)
def fillersR := Fintype.card f.J + Fintype.card f.X - Fintype.card f.O
inductive D
  | truth (z : f.X × Bool)
  | clause (j : f.J)
  | pad (r : Fin f.fillersL)
deriving Fintype
inductive Z
  | lit (o : f.O)
  | pad (r : Fin f.fillersR)
  | aux (i : f.X)
  | z
  | hub
deriving Fintype
abbrev Key := f.D × f.Z × Bool
inductive L (t : ℕ)
  | x | g | big | p
  | s (i : f.X)
  | main (u : f.D)
  | gamma (k : f.Key)
  | tip (r : Fin t)
deriving Fintype
inductive R (t : ℕ)
  | q | y
  | a (i : f.X)
  | main (w : f.Z)
  | alpha (k : f.Key)
  | tail (r : Fin t)
deriving Fintype

abbrev E (t : ℕ) := Edges (f.L t) (f.R t)

def direct : f.D → f.Z → Prop
  | .truth (i,b),.lit o => f.var o = i ∧ f.bad o = b
  | .clause j,.lit o => f.cl o = j
  | _,_ => False

def graph (t : ℕ) : Graph (f.L t) (f.R t)
  | .x,.q | .x,.a _ | .x,.tail _ => True
  | .g,.q | .g,.alpha _ => True
  | .big,.q | .big,.main _ => True
  | .p,.y | .p,.main .hub => True
  | .s i,.a j => i = j
  | .s _,.main .hub => True
  | .s i,.main (.aux j) => i = j
  | .main (.truth (i,_)),.a j => i = j
  | .main (.clause _),.y => True
  | .main u,.main w => f.direct u w
  | .main u,.alpha k => k.1 = u
  | .gamma k,.alpha a => k = a
  | .gamma k,.main w => k.2.1 = w
  | .tip i,.tail j => i = j
  | _,_ => False

theorem balance (t : ℕ) : Fintype.card (f.L t) = Fintype.card (f.R t) := by
  rw [← Fintype.card_congr (L.proxyTypeEquiv f t),← Fintype.card_congr (R.proxyTypeEquiv f t)]
  have hd : Fintype.card f.D = Fintype.card f.X * 2 + (Fintype.card f.J + f.fillersL) := by
    rw [← Fintype.card_congr (D.proxyTypeEquiv f)]
    simp
  have hz : Fintype.card f.Z = Fintype.card f.O + (f.fillersR + (Fintype.card f.X + 2)) := by
    rw [← Fintype.card_congr (Z.proxyTypeEquiv f)]
    simp
  simp only [Fintype.card_sum,Fintype.card_unit,hd,hz,fillersL,fillersR]
  omega

variable {f} {t : ℕ} {M : f.E t}
structure Near (f : Formula) (t : ℕ) (M : f.E t) (src : f.L t) (dst : f.R t) : Prop where
  valid : Valid (f.graph t) M
  left : ∀ u, u ∉ rows M ↔ u = src
  right : ∀ w, w ∉ cols M ↔ w = dst

variable {src : f.L t} {dst : f.R t}
theorem holes (v : Valid (f.graph t) M) (n : M.card+1 = Fintype.card (f.L t)) :
    ∃ src dst, Near f t M src dst := by
  have a := v.fr
  have b := v.fc
  rw [← f.balance] at b
  obtain ⟨u,p⟩ := card_eq_one.mp (show (freeL M).card = 1 by omega)
  obtain ⟨w,q⟩ := card_eq_one.mp (show (freeR M).card = 1 by omega)
  exact ⟨u,w,v,fun i => by rw [← free_l,p,mem_singleton],
    fun j => by rw [← free_r,q,mem_singleton]⟩

theorem Near.size (h : Near f t M src dst) : M.card+1 = Fintype.card (f.L t) := by
  have p : freeL M = {src} := by ext u; rw [free_l,h.left,mem_singleton]
  have := h.valid.fr
  rw [p,card_singleton,add_comm] at this
  exact this

theorem Near.rowMate (h : Near f t M src dst) {u : f.L t} (n : u ≠ src) : ∃ w, (u,w) ∈ M :=
  mem_rows.mp (by_contra fun z => n ((h.left _).mp z))

theorem Near.colMate (h : Near f t M src dst) {w : f.R t} (n : w ≠ dst) : ∃ u, (u,w) ∈ M :=
  mem_cols.mp (by_contra fun z => n ((h.right _).mp z))

def See (M : f.E t) (n : ℕ) (w : f.R t) :=
  ∃ u, Reach (f.graph t) M n u ∧ f.graph t u w

variable {n : ℕ}
theorem hit (h : Near f t M src dst) {u : f.L t} (r : Reach (f.graph t) M n u)
    (e : f.graph t u dst) : Short (f.graph t) M (n+1) :=
  r.hit h.valid e ((h.right _).mpr rfl)

theorem routes (v : Valid (f.graph t) M) {u : f.L t} (r : Reach (f.graph t) M n u)
    (i : f.D) (e : ∀ w c, f.graph t u (.alpha (i,w,c))) (w : f.Z) :
    See M (n+1) (.main w) := by
  by_contra no
  have forced (c : Bool) : (L.gamma (i,w,c),R.main w) ∈ M := by
    by_cases h : L.gamma (i,w,c) ∈ rows M
    · obtain ⟨j,p⟩ := mem_rows.mp h
      have g := v.edge p
      cases j <;> simp [graph] at g
      · subst_vars; exact p
      · subst_vars; exact (no ⟨_,.step r (e w c) p,rfl⟩).elim
    exact (no ⟨_,.free h,rfl⟩).elim
  have eq := v.right (forced true) (forced false)
  simp at eq

theorem mainRoutes (v : Valid (f.graph t) M) {i : f.D}
    (r : Reach (f.graph t) M n (.main i)) (w : f.Z) : See M (n+1) (.main w) :=
  routes v r i (fun _ _ => by cases i <;> rfl) w

theorem gRoutes (v : Valid (f.graph t) M)
    (r : Reach (f.graph t) M n .g) (w : f.Z) : See M (n+1) (.main w) :=
  routes v r (.clause (f.cl f.some.some)) (fun _ _ => trivial) w

theorem viaMain (h : Near f t M src dst) (b : ∀ w, See M n (.main w))
    (nt : ∀ i, dst ≠ .tail i) : Short (f.graph t) M (n+2) := by
  have endAt (u : f.L t) (e : f.graph t u dst) (avoid :
      ∀ j, f.graph t u j → j ≠ dst → ∃ w, j = .main w) : Short (f.graph t) M (n+2) := by
    by_cases eq : u = src
    · exact hit h (.free ((h.left _).mpr eq)) e
    obtain ⟨j,p⟩ := h.rowMate eq
    obtain ⟨w,rfl⟩ := avoid j (h.valid.edge p) (fun q => (h.right _).mpr q (col p))
    obtain ⟨a,r,g⟩ := b w
    exact hit h (.step r g p) e
  cases dst with
  | main w =>
    obtain ⟨u,r,g⟩ := b w
    exact (hit h r g).mono (by omega)
  | tail i => exact (nt i rfl).elim
  | q => apply endAt .big trivial; rintro (_|_|_|_|_|_) <;> simp [graph]
  | y => apply endAt .p trivial; rintro (_|_|_|_|_|_) <;> simp [graph]
  | a i => apply endAt (.s i) rfl; rintro (_|_|_|_|_|_) <;> simp [graph]; grind
  | alpha a => apply endAt (.gamma a) rfl; rintro (_|_|_|_|_|_) <;> simp [graph]; grind

theorem go {u v : f.L t} {w : f.R t} (r : Reach (f.graph t) M n u) (m : (v,w) ∈ M)
    (e : f.graph t u w) : Reach (f.graph t) M (n+1) v := .step r e m

theorem xRoute (h : Near f t M src dst) (r : Reach (f.graph t) M n .x)
    (freeQ : (L.x,R.q) ∉ M) :
    Short (f.graph t) M (n+3) ∨ (dst = .y ∧ Short (f.graph t) M (n+4)) := by
  by_cases q : f.graph t .x dst
  · exact Or.inl ((hit h r q).mono (by omega))
  obtain ⟨u,p⟩ := h.colMate (w := .q) (by rintro rfl; exact q trivial)
  have z : Reach (f.graph t) M (n+1) u := go r p trivial
  have g := h.valid.edge p
  have nt : ∀ i, dst ≠ .tail i := by rintro i rfl; exact q trivial
  cases u <;> simp [graph] at g
  · exact (freeQ p).elim
  · have all := gRoutes h.valid z
    cases dst with
    | y => exact Or.inr ⟨rfl,viaMain h all nt⟩
    | main w =>
      obtain ⟨i,hi,e⟩ := all w
      exact Or.inl (hit h hi e)
    | alpha a => exact Or.inl ((hit h z trivial).mono (by omega))
    | _ => exact (q trivial).elim
  · exact Or.inl (viaMain h (n := n+1) (fun _ => ⟨_,z,trivial⟩) nt)

theorem shortTail (h : Near f t M src (.tail i)) : Short (f.graph t) M 1 := by
  have free : L.tip i ∉ rows M := by
    intro m
    obtain ⟨w,p⟩ := mem_rows.mp m
    have g := h.valid.edge p
    cases w <;> simp [graph] at g
    subst_vars
    exact (h.right _).mpr rfl (col p)
  exact hit h (n := 0) (.free free) rfl

theorem uniform (h : Near f t M src dst) (base : ∀ i, src ≠ .tip i) :
    Short (f.graph t) M 4 := by
  by_cases b : ∃ i, dst = .tail i
  · obtain ⟨i,rfl⟩ := b
    exact (shortTail h).mono (by omega)
  push Not at b
  have r : Reach (f.graph t) M 0 src := .free ((h.left _).mpr rfl)
  have fin (u : f.D) (q : Reach (f.graph t) M 1 (.main u)) :=
    viaMain h (mainRoutes h.valid q) b
  cases src with
  | x =>
    rcases xRoute h r (fun e => (h.left _).mpr rfl (row e)) with l|l
    · exact l.mono (by omega)
    exact l.2
  | tip i => exact (base i rfl).elim
  | g => exact viaMain h (gRoutes h.valid (r.mono (show 0 ≤ 1 by omega))) b
  | main u => exact fin u (r.mono (by omega))
  | big => exact viaMain h (n := 2) (fun _ => ⟨_,r.mono (by omega),trivial⟩) b
  | p =>
    by_cases eq : R.y = dst
    · subst dst; exact (hit h r trivial).mono (by omega)
    obtain ⟨u,p⟩ := h.colMate eq
    have g := h.valid.edge p
    have z : Reach (f.graph t) M 1 u := go r p trivial
    cases u <;> simp [graph] at g
    · exact ((h.left _).mpr rfl (row p)).elim
    · exact fin _ z
  | gamma k =>
    by_cases eq : R.alpha k = dst
    · subst dst; exact (hit h r rfl).mono (by omega)
    obtain ⟨u,p⟩ := h.colMate eq
    have g := h.valid.edge p
    have z : Reach (f.graph t) M 1 u := go r p rfl
    cases u <;> simp [graph] at g
    · exact viaMain h (gRoutes h.valid z) b
    · exact fin _ z
    · subst_vars; exact ((h.left _).mpr rfl (row p)).elim
  | s i =>
    by_cases eq : R.a i = dst
    · subst dst; exact (hit h r rfl).mono (by omega)
    obtain ⟨u,p⟩ := h.colMate eq
    have g := h.valid.edge p
    have z : Reach (f.graph t) M 1 u := go r p rfl
    cases u <;> simp [graph] at g
    · rcases xRoute h z (fun e => by have := h.valid.left p e; cases this) with l|⟨e,_⟩
      · exact l
      subst dst
      obtain ⟨j,tj⟩ := h.rowMate (u := .p) (by simp)
      have a := h.valid.edge tj
      cases j <;> simp [graph] at a
      · exact ((h.right _).mpr rfl (col tj)).elim
      · rename_i w
        cases w <;> simp at a
        exact (hit h (go r tj trivial) trivial).mono (by omega)
    · subst_vars; exact ((h.left _).mpr rfl (row p)).elim
    · exact fin _ z

theorem prescribedBound (h : Near f t M .x dst) (ne : dst ≠ .y) :
    Short (f.graph t) M 3 := by
  have l := (h.left _).mpr rfl
  exact (xRoute h (n := 0) (.free l) (fun p => l (row p))).resolve_right fun q => ne q.1

def guard4 (f : Formula) := f.graph 1
theorem tipRoute {M : f.E 1} {dst : f.R 1} (h : Near f 1 M (.tip 0) dst) (v : Local f.guard4 M 4) :
    dst = .y ∧ (L.x,R.tail 0) ∈ M ∧ Short f.guard4 M 5 := by
  obtain ⟨u,p⟩ := h.colMate (w := .tail 0) (by
    rintro rfl
    exact v.2 ((shortTail h).mono (by omega)))
  have g := h.valid.edge p
  cases u <;> simp [graph] at g
  · have r : Reach f.guard4 M 1 .x := go (n := 0) (.free ((h.left _).mpr rfl)) p rfl
    rcases xRoute h r (fun m => by have := h.valid.left m p; cases this) with s|⟨q,b⟩
    · exact (v.2 s).elim
    exact ⟨q,p,b⟩
  · subst_vars; exact ((h.left _).mpr rfl (row p)).elim

theorem endpoints {M : f.E 1} {src : f.L 1} {dst : f.R 1} (h : Near f 1 M src dst) (v : Local f.guard4 M 4) :
    src = .tip 0 ∧ dst = .y ∧ Short f.guard4 M 5 := by
  have p : src = .tip 0 := by
    by_contra z
    exact v.2 (uniform h fun i => by rw [Subsingleton.elim i 0]; exact z)
  subst src
  have q := tipRoute h v
  exact ⟨rfl,q.1,q.2.2⟩

theorem decode (h : Near f t M src .y) (v : Local (f.graph t) M (n+3))
    (rx : Reach (f.graph t) M n .x) (atX : src = .x ∨ ∃ i, src = .tip i)
    (used : ∀ w, (L.x,w) ∈ M → ∃ i, w = .tail i) : f.Sat := by
  have no {u : f.L t} (r : Reach (f.graph t) M (n+2) u) (g : f.graph t u .y) : False :=
    v.2 (hit h r g)
  obtain ⟨w,pw⟩ := h.rowMate (u := .p) (by rcases atX with rfl|⟨_,rfl⟩ <;> simp)
  have eg := h.valid.edge pw
  cases w <;> simp [graph] at eg
  · exact ((h.right _).mpr rfl (col pw)).elim
  rename_i colZ
  cases colZ <;> simp at eg
  have avoid {u : f.L t} (r : Reach (f.graph t) M (n+1) u) (g : f.graph t u (.main .hub)) :
      False := no (go r pw g) trivial
  obtain ⟨u,pq⟩ := h.colMate (w := .q) (by simp)
  have eq : u = .g := by
    have g := h.valid.edge pq
    cases u <;> simp [graph] at g ⊢
    · obtain ⟨_,e⟩ := used _ pq; cases e
    · exact avoid (go rx pq trivial) trivial
  subst u
  have rg := go rx pq trivial
  have chooseTruth (i : f.X) : ∃ b, (L.main (.truth (i,b)),R.a i) ∈ M := by
    obtain ⟨u,p⟩ := h.colMate (w := .a i) (by simp)
    have g := h.valid.edge p
    cases u <;> simp [graph] at g
    · obtain ⟨_,e⟩ := used _ p; cases e
    · exact (avoid (go rx p trivial) trivial).elim
    rename_i u
    rcases u with ⟨⟨j,b⟩⟩|j|j <;> simp at g
    subst j
    exact ⟨b,p⟩
  let σ := fun i => (chooseTruth i).choose
  refine ⟨σ,?_⟩
  intro j
  obtain ⟨w,p⟩ := h.rowMate (u := .main (.clause j)) (by
    rcases atX with rfl|⟨_,rfl⟩ <;> simp)
  have g := h.valid.edge p
  cases w <;> simp [graph] at g
  · exact ((h.right _).mpr rfl (col p)).elim
  · rename_i w
    cases w <;> simp [direct] at g
    rename_i o
    refine ⟨o,g,fun e => ?_⟩
    have rt := go rx (chooseTruth (f.var o)).choose_spec trivial
    exact no (go rt p (show f.var o = f.var o ∧ f.bad o = σ (f.var o) from ⟨rfl,e.symm⟩)) trivial
  · exact (no (go rg p trivial) trivial).elim

theorem sound {M : f.E 1} {src : f.L 1} {dst : f.R 1} (h : Near f 1 M src dst) (v : Local f.guard4 M 4) : f.Sat := by
  obtain ⟨rfl,rfl,_⟩ := endpoints h v
  have m := (tipRoute h v).2.1
  exact decode (n := 1) h v (go (.free ((h.left _).mpr rfl)) m rfl)
    (Or.inr ⟨_,rfl⟩) (fun _ p => ⟨_,h.valid.left p m⟩)

structure Choice (f : Formula) where
  val : f.X → Bool
  pick : f.J → f.O
  own : ∀ j, f.cl (pick j) = j

variable (c : f.Choice)
inductive Mark (t : ℕ) : f.L t → f.R t → Prop
  | gq : Mark t .g .q
  | bz : Mark t .big (.main .z)
  | ph : Mark t .p (.main .hub)
  | port (i) : Mark t (.s i) (.main (.aux i))
  | truth (i) : Mark t (.main (.truth (i,c.val i))) (.a i)
  | literal (j) : Mark t (.main (.clause j)) (.main (.lit (c.pick j)))
  | tail (i) : Mark t .x (.tail i)

def middle (t : ℕ) : Graph (f.L t) (f.R t)
  | .gamma a,.alpha b => a = b
  | _,_ => False

theorem marked (ht : t ≤ 1) :
    Valid (f.graph t) (pairs (Mark c t)) := by
  constructor
  · intro u w h
    cases mem_pairs.mp h <;> first | trivial | exact c.own _
  · intro u v w e p
    have a := mem_pairs.mp e
    have b := mem_pairs.mp p
    cases a <;> cases b <;> try rfl
    congr 1
    apply Fin.ext
    omega
  · intro w u v e p
    have a := mem_pairs.mp e
    have b := mem_pairs.mp p
    have inj : Function.Injective c.pick := Function.LeftInverse.injective c.own
    generalize hw : w = v' at b
    cases a <;> cases b <;> simp at hw ⊢
    all_goals first | exact hw | exact inj hw | grind

def Source (src : f.L t) := (t = 0 ∧ src = .x) ∨ ∃ i, src = .tip i

structure Keep (M : f.E t) (src : f.L t) : Prop where
  valid : Valid (f.graph t) M
  l : src ∉ rows M
  r : R.y ∉ cols M
  locked : ∀ ⦃u w⦄, Mark c t u w → (u,w) ∈ M
  privL : ∀ k, L.gamma k ∈ rows M
  privR : ∀ k, R.alpha k ∈ cols M

theorem initial (ht : t ≤ 1) (s : Source src) :
    ∃ M : f.E t, Keep c M src := by
  let A := pairs (Mark c t)
  let B := pairs (middle (f := f) t)
  have a := marked c ht
  have b : Valid (f.graph t) B := by
    constructor
    · rintro u w e
      cases u <;> cases w <;> simp [B,middle] at e
      exact e
    · intro u v w e p
      cases u <;> cases v <;> simp [B,middle] at e
      cases w <;> simp [B,middle] at p
      exact congrArg _ (e.symm.trans p)
    · intro w u v e p
      cases u <;> cases w <;> simp [B,middle] at e
      cases v <;> simp [B,middle] at p
      exact congrArg _ (e.trans p.symm)
  have sat (k : f.Key) : (L.gamma k,R.alpha k) ∈ A ∪ B :=
    mem_union_right _ (mem_pairs.mpr rfl)
  refine ⟨A ∪ B,a.join b ?_ ?_,?_,?_,fun _ _ h => mem_union_left _ (mem_pairs.mpr h),
     fun k => row (sat k),fun k => col (sat k)⟩
  · intro u h g
    obtain ⟨w,p⟩ := mem_rows.mp h
    obtain ⟨v,q⟩ := mem_rows.mp g
    cases mem_pairs.mp p <;> simp [B,middle] at q
  · intro u h g
    obtain ⟨w,p⟩ := mem_cols.mp h
    obtain ⟨v,q⟩ := mem_cols.mp g
    cases mem_pairs.mp p <;> cases v <;> simp [B,middle] at q
  · intro h
    obtain ⟨w,e⟩ := mem_rows.mp h
    rcases mem_union.mp e with p|p
    · rcases s with ⟨ht,rfl⟩|⟨i,rfl⟩
      · cases mem_pairs.mp p
        rename_i i
        exact Fin.elim0 (ht ▸ i)
      · cases mem_pairs.mp p
    rcases s with ⟨_,rfl⟩|⟨i,rfl⟩ <;> simp [B,middle] at p
  · intro h
    obtain ⟨u,e⟩ := mem_cols.mp h
    rcases mem_union.mp e with p|p
    · cases mem_pairs.mp p
    cases u <;> simp [B,middle] at p

variable {c}
theorem complete (ht : t ≤ 1) (s : Source src) (c : f.Choice) :
    ∃ M, Near f t M src .y ∧ Keep c M src := by
  obtain ⟨W,w⟩ := initial c ht s
  obtain ⟨M,m,maxi⟩ := exists_max_image (family (fun P => Keep c P src)) card
    ⟨W,mem_family.mpr w⟩
  have h := mem_family.mp m
  have l := h.valid.fr
  have r := h.valid.fc
  rw [← f.balance] at r
  by_cases few : (freeL M).card ≤ 1
  · have a := eq_of_subset_of_card_le (singleton_subset_iff.mpr (free_l.mpr h.l))
      (by rw [card_singleton]; exact few)
    have b := eq_of_subset_of_card_le (singleton_subset_iff.mpr (free_r.mpr h.r))
      (by rw [card_singleton]; omega)
    exact ⟨M,⟨h.valid,fun i => by rw [← free_l,← a,mem_singleton],
      fun j => by rw [← free_r,← b,mem_singleton]⟩,h⟩
  have left : ∃ u, L.main u ∉ rows M := by
    by_contra! no
    have sub : freeL M ⊆ {src} := by
      intro u hu
      have e := free_l.mp hu
      rw [mem_singleton]
      cases u with
      | x =>
        rcases s with ⟨_,rfl⟩|⟨i,_⟩
        · rfl
        exact (e (row (h.locked (.tail i)))).elim
      | tip i =>
        rcases s with ⟨z,_⟩|⟨j,rfl⟩
        · exact Fin.elim0 (z ▸ i)
        congr 1
        apply Fin.ext
        omega
      | g => exact (e (row (h.locked .gq))).elim
      | big => exact (e (row (h.locked .bz))).elim
      | p => exact (e (row (h.locked .ph))).elim
      | s i => exact (e (row (h.locked (.port i)))).elim
      | main i => exact (e (no i)).elim
      | gamma k => exact (e (h.privL k)).elim
    exact few ((card_le_card sub).trans (card_singleton _).le)
  have right : ∃ w, R.main w ∉ cols M := by
    by_contra! no
    have sub : freeR M ⊆ {R.y} := by
      intro j hj
      have e := free_r.mp hj
      rw [mem_singleton]
      cases j with
      | y => rfl
      | q => exact (e (col (h.locked .gq))).elim
      | tail i => exact (e (col (h.locked (.tail i)))).elim
      | a i => exact (e (col (h.locked (.truth i)))).elim
      | main i => exact (e (no i)).elim
      | alpha k => exact (e (h.privR k)).elim
    have := card_le_card sub
    rw [card_singleton] at this
    omega
  obtain ⟨i,fi⟩ := left
  obtain ⟨j,fj⟩ := right
  let k : f.Key := (i,j,false)
  have mid : (L.gamma k,R.alpha k) ∈ M := by
    obtain ⟨v,p⟩ := mem_rows.mp (h.privL k)
    have g := h.valid.edge p
    cases v <;> simp [graph,k] at g
    · subst_vars; exact (fj (col p)).elim
    · subst_vars; exact p
  let N := M.erase (L.gamma k,R.alpha k)
  let P := insert (L.main i,R.alpha k) N
  let Q := insert (L.gamma k,R.main j) P
  have vn : Valid (f.graph t) N := h.valid.sub (erase_subset _ _)
  have fre : L.main i ∉ rows N := by
    intro a
    obtain ⟨_,e⟩ := mem_rows.mp a
    exact fi (row (mem_erase.mp e).2)
  have fcol : R.alpha k ∉ cols N := by
    intro a
    obtain ⟨_,e⟩ := mem_cols.mp a
    exact (mem_erase.mp e).1 (Prod.ext (h.valid.right (mem_erase.mp e).2 mid) rfl)
  have vp : Valid (f.graph t) P := vn.add (by cases i <;> rfl) fre fcol
  have frow : L.gamma k ∉ rows P := by
    intro a
    obtain ⟨_,e⟩ := mem_rows.mp a
    have q := (mem_insert.mp e).resolve_left (by simp)
    exact (mem_erase.mp q).1 (Prod.ext rfl (h.valid.left (mem_erase.mp q).2 mid))
  have freeJ : R.main j ∉ cols P := by
    intro a
    obtain ⟨_,e⟩ := mem_cols.mp a
    exact fj (col (mem_erase.mp ((mem_insert.mp e).resolve_left (by simp))).2)
  have vq : Valid (f.graph t) Q := vp.add rfl frow freeJ
  have better : Keep c Q src := by
    refine ⟨vq,?_,?_,?_,?_,?_⟩
    · intro a
      obtain ⟨_,e⟩ := mem_rows.mp a
      rcases mem_insert.mp e with g|e
      · rcases s with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp at g
      rcases mem_insert.mp e with g|e
      · rcases s with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp at g
      exact h.l (row (mem_erase.mp e).2)
    · intro a
      obtain ⟨_,e⟩ := mem_cols.mp a
      simp [Q,P,N] at e
      exact h.r (col e)
    · intro u v p
      exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr
        ⟨by cases p <;> simp,h.locked p⟩))
    · intro u
      by_cases e : u = k
      · subst u; exact row (mem_insert_self _ _)
      obtain ⟨v,p⟩ := mem_rows.mp (h.privL u)
      exact row (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨by simp [e],p⟩)))
    · intro u
      by_cases e : u = k
      · subst u; exact col (mem_insert_of_mem (mem_insert_self _ _))
      obtain ⟨v,p⟩ := mem_cols.mp (h.privR u)
      exact col (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨by simp [e],p⟩)))
  have g := maxi Q (mem_family.mpr better)
  dsimp [Q,P,N] at g
  rw [card_insert_of_notMem (fun e => frow (row e)),card_insert_of_notMem (fun e => fre (row e)),
    card_erase_of_mem mid] at g
  omega

end Formula
end Guard
end Matching
