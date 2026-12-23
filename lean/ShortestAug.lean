module
public import PrivatePath

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
variable {L R : Type} [Fintype L] [Fintype R]
variable {G : Graph L R} {M N : Edges L R} {j k d : ℕ}

variable {a n r m : ℕ}

/-- A shortest augmentation, with its forward-step cost. -/
def Next (G : Graph L R) (M N : Edges L R) (n : ℕ) :=
  ∃ x y P, Aug G M x y n P ∧ ell G M = n ∧ N = flip M P

omit [Fintype L] [Fintype R] in
theorem Next.spec (v : Valid G M) (t : Next G M N n) :
    Valid G N ∧ N.card = M.card + 1 ∧ (N \ M).card = n ∧ ell G M = n ∧ 0 < n := by
  obtain ⟨x,y,P,h,e,rfl⟩ := t
  obtain ⟨u,c,p⟩ := flip_spec v h
  refine ⟨u,c,by rw [p,h.2.2.2.2.1],e,?_⟩
  have w := h.2.2.1
  cases w <;> omega

theorem next_exists (v : Valid G M) (h : M.card < nu G) : ∃ N n, Next G M N n := by
  have e := mt v.ell_top.mp (ne_of_lt h)
  unfold ell at e
  split at e
  · rename_i ex
    obtain ⟨x,y,d,P,le,a⟩ := Nat.find_spec ex
    have eq := le_antisymm le (Nat.find_min' ex (show Short G M d from ⟨_,_,_,_,le_rfl,a⟩))
    exact ⟨flip M P,d,x,y,P,a,by rw [ell,dite_eq_left ex,eq],rfl⟩
  · exact (e rfl).elim

omit [Fintype L] [Fintype R] in
theorem two_steps {T : Edges L R} (v : Valid G M) (a : Next G M N n) (b : Next G N T m) :
    2*n ≤ (T \ M).card ∧ (T \ M).card ≤ n+m := by
  obtain ⟨u,c,p,e,l⟩ := a.spec v
  obtain ⟨w,f,q,_⟩ := b.spec u
  constructor
  · have h : Local G M (n-1) := local_iff.mpr ⟨v,by
      rw [e,ENat.natCast_lt_natCast]; omega⟩
    have z := h.charge w
    rw [show T.card - M.card = 2 by omega,show n-1+1=n by omega,Nat.mul_comm] at z
    exact z
  · have s : T \ M ⊆ (N \ M) ∪ (T \ N) := by
      intro x hx
      simp only [mem_sdiff,mem_union] at *
      tauto
    exact (card_le_card s).trans ((card_union_le _ _).trans (by omega))

theorem monotone_step (v : Valid G M) (t : Next G M N n) : ell G M ≤ ell G N := by
  obtain ⟨u,_,_,e,_⟩ := t.spec v
  rcases eq_or_lt_of_le u.le with eq|lt
  · rw [u.ell_top.mpr eq]
    exact le_top
  obtain ⟨T,m,b⟩ := next_exists u lt
  have := two_steps v t b
  rw [e,(b.spec u).2.2.2.1,ENat.natCast_le_natCast]
  omega

theorem interpolate (h : beta G k ≤ n) (l : n ≤ nu G) :
    ∃ M, Local G M k ∧ M.card = n := by
  induction n, h using Nat.le_induction with
  | base => exact minimum G k
  | succ n hn ih =>
    obtain ⟨M,v,c⟩ := ih (by omega)
    obtain ⟨N,d,t⟩ := next_exists v.1 (by omega)
    obtain ⟨u,f,_⟩ := t.spec v.1
    exact ⟨N,local_iff.mpr ⟨u,lt_of_lt_of_le (local_iff.mp v).2 (monotone_step v.1 t)⟩,
      by omega⟩

theorem exact_size (G : Graph L R) (k a : ℕ) :
    beta G k ≤ nu G - a ↔ ∃ M, Local G M k ∧ M.card = nu G - a :=
  ⟨fun h => interpolate h (Nat.sub_le _ _),fun ⟨_,v,c⟩ => c ▸ v.le⟩

theorem HasPerfect.size (h : HasPerfect G) :
    nu G = Fintype.card L ∧ Fintype.card L = Fintype.card R := by
  obtain ⟨M,v,p⟩ := h
  obtain ⟨l,r⟩ := v.sizes p
  obtain ⟨N,u,e⟩ := maximum G
  have := u.fr
  have := v.le
  omega

theorem worst_gt (G : Graph L R) (k : ℕ) :
    (k : ℕ∞) < worst G ↔ ∃ M, Local G M k ∧ M.card + 1 = Fintype.card L := by
  unfold worst
  rw [Finset.lt_sup_iff]
  simp only [mem_family,local_iff]
  constructor
  · rintro ⟨M,⟨v,c⟩,l⟩
    exact ⟨M,⟨v,l⟩,c⟩
  · rintro ⟨M,⟨v,l⟩,c⟩
    exact ⟨M,⟨v,c⟩,l⟩

theorem threshold (h : HasPerfect G) (k : ℕ) :
    beta G k < Fintype.card L ↔ (k : ℕ∞) < worst G := by
  rw [worst_gt]
  constructor
  · intro l
    have := h.size
    obtain ⟨M,v,c⟩ := (exact_size G k 1).mp (by omega)
    exact ⟨_,v,by omega⟩
  · rintro ⟨M,v,c⟩
    have := v.le
    omega

omit [Fintype L] [Fintype R] in
theorem reach_zero {x : L} : Reach G M 0 x ↔ x ∉ rows M := by
  constructor
  · intro h; cases h with | free p => exact p
  · exact fun h => .free h

omit [Fintype L] [Fintype R] in
theorem reach_succ {x : L} : Reach G M (n+1) x ↔
    x ∉ rows M ∨ ∃ z y, Reach G M n z ∧ G z y ∧ (x,y) ∈ M := by
  constructor
  · intro h
    cases h with
    | free p => exact .inl p
    | step r e p => exact .inr ⟨_,_,r,e,p⟩
  · rintro (p|⟨z,y,r,e,p⟩)
    · exact .free p
    · exact .step r e p

def Clear (G : Graph L R) (X : Finset L) (Y : Finset R) :=
  ∀ x ∈ X, ∀ y ∈ Y, ¬ G x y
def Allowed (G : Graph L R) (X : Finset L) (Y : Finset R) (k : ℕ) : Graph L R :=
  fun i b => G i b ∧ i ∉ X ∧ b ∉ Y ∧
    (k = 2 → ∀ x ∈ X, ∀ y ∈ Y, G x b → ¬ G i y)

omit [Fintype R] in
@[simp] theorem free_l {x : L} : x ∈ freeL M ↔ x ∉ rows M := by simp [freeL]
omit [Fintype L] in
@[simp] theorem free_r {y : R} : y ∈ freeR M ↔ y ∉ cols M := by simp [freeR]

theorem small (hk : k = 1 ∨ k = 2) :
    Local G M k ↔ Clear G (freeL M) (freeR M) ∧
      Valid (Allowed G (freeL M) (freeR M) k) M := by
  constructor
  · intro a
    refine ⟨?_,⟨?_,a.1.left,a.1.right⟩⟩
    · intro x fx y fy e
      exact a.2 ((((Reach.free (n := 0) (free_l.mp fx)).hit a.1 e (free_r.mp fy))).mono (by omega))
    · intro i b p
      refine ⟨a.1.edge p,fun h => free_l.mp h (row p),fun h => free_r.mp h (col p),?_⟩
      intro eq x fx y fy xb iy
      have r : Reach G M 1 i := .step (.free (free_l.mp fx)) xb p
      exact a.2 ((r.hit a.1 iy (free_r.mp fy)).mono (by omega))
  · rintro ⟨c,v⟩
    have u : Valid G M := ⟨fun _ _ p => (v.edge p).1,v.left,v.right⟩
    apply local_intro u
    intro n i y lt r e
    by_contra fy
    cases n with
    | zero => exact c _ (free_l.mpr (reach_zero.mp r)) _ (free_r.mpr fy) e
    | succ n =>
      rcases reach_succ.mp r with f|⟨x,b,h,g,p⟩
      · exact c _ (free_l.mpr f) _ (free_r.mpr fy) e
      have : n = 0 := by omega
      subst n
      exact (v.edge p).2.2.2 (by omega) _ (free_l.mpr (reach_zero.mp h)) _ (free_r.mpr fy) g e

/-- A perfect matching on the undeleted vertices, using only allowed edges. -/
def Test (G : Graph L R) (k : ℕ) (X : Finset L) (Y : Finset R) :=
  Clear G X Y ∧ ∃ M, freeL M = X ∧ freeR M = Y ∧ Valid (Allowed G X Y k) M

theorem exposed (G : Graph L R) (hk : k = 1 ∨ k = 2) (ha : a ≤ nu G) :
    beta G k ≤ nu G - a ↔
      ∃ X Y, X.card = Fintype.card L - nu G + a ∧
        Y.card = Fintype.card R - nu G + a ∧ Test G k X Y := by
  rw [exact_size]
  obtain ⟨N,v,b⟩ := maximum G
  have := v.fr
  have := v.fc
  constructor
  · rintro ⟨M,m,c⟩
    have := m.1.fr
    have := m.1.fc
    obtain ⟨clear,u⟩ := (small hk).mp m
    exact ⟨_,_,by omega,by omega,clear,M,rfl,rfl,u⟩
  · rintro ⟨X,Y,l,_,clear,M,rfl,rfl,u⟩
    have m := (small hk).mpr ⟨clear,u⟩
    have := m.1.fr
    exact ⟨M,m,by omega⟩

def T (G : Graph L R) (M : Edges L R) (x : L) :=
  univ.filter fun i => ∃ b, G x b ∧ (i,b) ∈ M
def U (G : Graph L R) (M : Edges L R) (y : R) :=
  univ.filter fun b => ∃ i, G i y ∧ (i,b) ∈ M

theorem rectangle (v : Valid G M) {x : L} {y : R} (fx : freeL M = {x})
    (fy : freeR M = {y}) (xy : ¬ G x y) :
    (3 : ℕ∞) < ell G M ↔ Clear G (T G M x) (U G M y) := by
  have l : ∀ z, z ∉ rows M ↔ z = x := fun z => by rw [← free_l,fx,mem_singleton]
  have r : ∀ b, b ∉ cols M ↔ b = y := fun b => by rw [← free_r,fy,mem_singleton]
  change (↑(2+1 : ℕ) : ℕ∞) < ell G M ↔ _
  rw [← not_le,ell_le,short_iff v]
  constructor
  · intro h i hi b hb e
    obtain ⟨c,g,a⟩ := (mem_filter.mp hi).2
    obtain ⟨z,j,p⟩ := (mem_filter.mp hb).2
    exact h ⟨z,y,.step (.step (.free ((l x).mpr rfl)) g a) e p,j,(r y).mpr rfl⟩
  · rintro c ⟨z,b,h,e,f⟩
    obtain rfl := (r b).mp f
    rcases reach_succ.mp h with h|⟨i,t,hi,g,p⟩
    · exact xy ((l z).mp h ▸ e)
    have ht : t ∈ U G M b := mem_filter.mpr ⟨mem_univ _,z,e,p⟩
    rcases reach_succ.mp hi with h|⟨w,s,hw,a,q⟩
    · have g' : G x t := (l i).mp h ▸ g
      exact c z (mem_filter.mpr ⟨mem_univ _,t,g',p⟩) _ ht (v.edge p)
    · have a' : G x s := (l w).mp (reach_zero.mp hw) ▸ a
      exact c i (mem_filter.mpr ⟨mem_univ _,s,a',q⟩) _ ht g

def neighbors (G : Graph L R) (X : Finset L) : Finset R :=
  univ.filter fun y => ∃ x ∈ X, G x y

omit [Fintype L] in
@[simp] theorem nb {X : Finset L} {y : R} : y ∈ neighbors G X ↔ ∃ x ∈ X, G x y := by
  simp [neighbors]

def Surplus (G : Graph L R) (r : ℕ) :=
  ∀ X : Finset L, X.Nonempty →
    min (Fintype.card L) (X.card + r) ≤ (neighbors G X).card

def Block (G : Graph L R) (M : Edges L R) (X : Finset L) (Y : Finset R) :=
  Valid G M ∧ rows M = X ∧ cols M = Y

theorem hall [DecidableEq R] {X : Finset L} {Y : Finset R} (eq : X.card = Y.card)
    (h : ∀ S ⊆ X, S.card ≤ (neighbors G S ∩ Y).card) :
    ∃ M, Block G M X Y := by
  let t : X → Finset R := fun i => Y.filter (G i.val)
  have p : ∀ s : Finset X, s.card ≤ (s.biUnion t).card := by
    intro s
    let A := s.image (fun i : X => i.val)
    have b : A ⊆ X := by
      intro i hi
      obtain ⟨z,_,rfl⟩ := mem_image.mp hi
      exact z.property
    have c : A.card = s.card := card_image_of_injective _ Subtype.val_injective
    rw [← c]
    apply (h _ b).trans
    apply card_le_card
    intro j hj
    obtain ⟨i,hi,e⟩ := nb.mp (mem_inter.mp hj).1
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨(mem_inter.mp hj).2,e⟩⟩
  obtain ⟨f,inj,a⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp p
  let B := (univ : Finset X).image fun i => (i.val,f i)
  have m {i j} : (i,j) ∈ B ↔ ∃ z : X, z.val = i ∧ f z = j := by
    simp [B,mem_image]
  have v : Valid G B := by
    constructor
    · intro i j e
      obtain ⟨z,rfl,rfl⟩ := m.mp e
      exact (mem_filter.mp (a z)).2
    · intro i j k u w
      obtain ⟨z,rfl,rfl⟩ := m.mp u
      obtain ⟨s,e,rfl⟩ := m.mp w
      exact congrArg f (Subtype.ext e.symm)
    · intro j i k u w
      obtain ⟨z,rfl,rfl⟩ := m.mp u
      obtain ⟨s,rfl,e⟩ := m.mp w
      exact congrArg Subtype.val (inj e.symm)
  have l : rows B = X := by
    ext i
    constructor
    · intro h
      obtain ⟨j,p⟩ := mem_rows.mp h
      obtain ⟨z,rfl,_⟩ := m.mp p
      exact z.property
    · exact fun a => row (m.mpr ⟨⟨i,a⟩,rfl,rfl⟩)
  refine ⟨_,v,l,eq_of_subset_of_card_le ?_ (by rw [v.nc,← eq,← l,v.nr])⟩
  intro j hj
  obtain ⟨i,e⟩ := mem_cols.mp hj
  obtain ⟨z,_,rfl⟩ := m.mp e
  exact (mem_filter.mp (a z)).1

theorem box {X : Finset L} {Y : Finset R} (eq : X.card = Y.card)
    (h : ∀ i ∈ X, ∀ j ∈ Y, G i j) : ∃ M, Block G M X Y := by
  apply hall eq
  intro S s
  rcases S.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  have b : Y ⊆ neighbors G S ∩ Y := fun j hj =>
    mem_inter.mpr ⟨nb.mpr ⟨x,hx,h x (s hx) j hj⟩,hj⟩
  exact (card_le_card s).trans (eq ▸ card_le_card b)

def ExtendsThrough (G : Graph L R) (r : ℕ) :=
  ∀ M, Valid G M → M.card ≤ r → ∃ N, Valid G N ∧ Perfect N ∧ M ⊆ N

theorem Surplus.extend (s : Surplus G r) (bal : Fintype.card L = Fintype.card R) :
    ExtendsThrough G r := by
  intro M v a
  have l := v.fr
  have c := v.fc
  have eq : (freeL M).card = (freeR M).card := by omega
  have h : ∀ X ⊆ freeL M, X.card ≤ (neighbors G X ∩ freeR M).card := by
    intro X sub
    rcases X.eq_empty_or_nonempty with e|p
    · simp [e]
    have le := card_le_card sub
    have g := s X p
    have b := card_sdiff_add_card_inter (neighbors G X) (cols M)
    have t := card_le_card (inter_subset_right (s₁ := neighbors G X) (s₂ := cols M))
    rw [v.nc] at t
    have eq' : neighbors G X ∩ freeR M = neighbors G X \ cols M := by ext; simp
    rw [eq']
    omega
  obtain ⟨P,w,b,d⟩ := hall eq h
  have u := w.join v (by rw [b]; exact fun _ a => free_l.mp a)
    (by rw [d]; exact fun _ a => free_r.mp a)
  refine ⟨_,u,?_,subset_union_right⟩
  constructor
  · rw [rows,image_union]
    change rows P ∪ rows M = _
    rw [b]
    exact sdiff_union_of_subset (subset_univ _)
  · rw [cols,image_union]
    change cols P ∪ cols M = _
    rw [d]
    exact sdiff_union_of_subset (subset_univ _)

theorem Surplus.perfect (s : Surplus G r) (bal : Fintype.card L = Fintype.card R) :
    HasPerfect G := by
  obtain ⟨N,v,p,_⟩ := s.extend bal ∅ (empty_valid G) (by simp)
  exact ⟨N,v,p⟩

def reached (G : Graph L R) (M : Edges L R) (i : ℕ) := univ.filter (Reach G M i)
omit [Fintype R] in
@[simp] theorem in_reached {x : L} : x ∈ reached G M n ↔ Reach G M n x := by
  simp [reached]

theorem Local.growth (v : Local G M k) (lt : n < k) :
    (freeL M).card + (neighbors G (reached G M n)).card ≤ (reached G M (n+1)).card ∧
    (neighbors G (reached G M n)).card ≤ M.card := by
  let F := frontier G M (n+1)
  have w : Valid G F := v.1.sub (filter_subset _ _)
  have h : neighbors G (reached G M n) ⊆ cols F := by
    intro y hy
    obtain ⟨x,hx,e⟩ := nb.mp hy
    obtain ⟨z,p,r⟩ := v.cover (in_reached.mp hx) e lt
    exact col (x := z) (mem_filter.mpr ⟨p,r⟩)
  have s : freeL M ∪ rows F ⊆ reached G M (n+1) := by
    intro x hx
    apply in_reached.mpr
    rcases mem_union.mp hx with a|a
    · exact .free (free_l.mp a)
    obtain ⟨y,b⟩ := mem_rows.mp a
    exact (mem_filter.mp b).2
  have dj : Disjoint (freeL M) (rows F) := by
    apply disjoint_left.mpr
    intro x p q
    obtain ⟨y,b⟩ := mem_rows.mp q
    exact free_l.mp p (row (mem_filter.mp b).1)
  have c := card_le_card s
  rw [card_union_of_disjoint dj,w.nr] at c
  have b := card_le_card h
  rw [w.nc] at b
  have z : F.card ≤ M.card := card_filter_le _ _
  omega

theorem Local.expand (v : Local G M k) (s : Surplus G r) (f : M.card < Fintype.card L)
    (l : n ≤ k) : 1 + n*(r+1) ≤ (reached G M n).card := by
  have t := v.1.fr
  induction n with
  | zero =>
    have h : freeL M ⊆ reached G M 0 := fun _ p => in_reached.mpr (.free (free_l.mp p))
    have := card_le_card h
    omega
  | succ n ih =>
    have a := ih (by omega)
    have b := s (reached G M n) (card_pos.mp (by omega))
    have g := v.growth l
    rw [Nat.succ_mul]
    omega

theorem Surplus.bound (s : Surplus G r) :
    worst G ≤ (↑((Fintype.card L + r) / (r+1)) : ℕ∞) := by
  rw [← not_lt,worst_gt]
  rintro ⟨M,v,c⟩
  have h := v.expand s (by omega) le_rfl
  have l := card_le_univ (reached G M ((Fintype.card L + r) / (r+1)))
  have a := Nat.mod_add_div (Fintype.card L + r) (r+1)
  rw [Nat.mul_comm] at a
  have b := Nat.mod_lt (Fintype.card L + r) (show 0 < r+1 by omega)
  omega

/-- Initial segments, used for the extremal example and the matrix blocks. -/
def first (n t : ℕ) := (univ : Finset (Fin n)).filter (fun i => i.val < t)
@[simp] theorem in_first {i : Fin n} : i ∈ first n k ↔ i.val < k := by simp [first]
@[simp] theorem first_card (n t : ℕ) : (first n t).card = min n t := by
  let f : Fin (min n t) → Fin n := fun i => ⟨i.val,by omega⟩
  have e : first n t = univ.image f := by
    ext i
    rw [in_first,mem_image]
    constructor
    · intro h
      exact ⟨⟨i.val,by omega⟩,mem_univ _,rfl⟩
    · rintro ⟨j,_,rfl⟩
      dsimp [f]; omega
  have inj : Function.Injective f := fun _ _ h => Fin.ext (congrArg (fun i : Fin n => i.val) h)
  rw [e,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

def stair (n r : ℕ) : Graph (Fin n) (Fin n) := fun i j => j.val ≤ i.val + r
def shift (n : ℕ) : Edges (Fin n) (Fin n) := pairs fun i j => i.val = j.val + 1

theorem stair_surplus (n r : ℕ) : Surplus (stair n r) r := by
  intro X h
  obtain ⟨i,p,a⟩ := exists_max_image X Fin.val h
  have b : X ⊆ first n (i.val+1) := fun j q => in_first.mpr (Nat.lt_succ_of_le (a j q))
  have c : first n (i.val+1+r) ⊆ neighbors (stair n r) X := by
    intro j q
    have := in_first.mp q
    exact nb.mpr ⟨i,p,show j.val ≤ i.val+r by omega⟩
  have f := card_le_card b
  have g := card_le_card c
  rw [first_card] at f g
  rw [Fintype.card_fin]
  omega

theorem succ_le_enat {i : ℕ} {u : ℕ∞} (h : (i : ℕ∞) < u) : (↑(i+1) : ℕ∞) ≤ u := by
  by_cases e : u = ⊤
  · rw [e]; exact le_top
  obtain ⟨j,rfl⟩ := ENat.ne_top_iff_exists.mp e
  exact ENat.natCast_le_natCast.mpr (ENat.natCast_lt_natCast.mp h)

theorem stair_tight (hr : r < n) :
    worst (stair n r) = (↑((n+r)/(r+1)) : ℕ∞) := by
  let t := (n+r)/(r+1)
  have v : Valid (stair n r) (shift n) := by
    constructor
    · intro i j h
      simp only [shift,mem_pairs] at h
      unfold stair
      omega
    · intro i j b h f
      simp only [shift,mem_pairs] at h f
      exact Fin.ext (by omega)
    · intro i j b h f
      simp only [shift,mem_pairs] at h f
      exact Fin.ext (by omega)
  have row0 (i : Fin n) : i ∉ rows (shift n) ↔ i.val = 0 := by
    rw [mem_rows]
    simp only [shift,mem_pairs]
    constructor
    · intro h
      by_contra hi
      exact h ⟨⟨i.val-1,by omega⟩,by simp only; omega⟩
    · rintro h ⟨j,p⟩
      omega
  have size : (shift n).card + 1 = Fintype.card (Fin n) := by
    have q : freeL (shift n) = {⟨0,by omega⟩} := by
      ext i
      rw [free_l,row0,mem_singleton,Fin.ext_iff]
    have := v.fr
    rw [q,card_singleton] at this
    omega
  have dist {k i} (h : Reach (stair n r) (shift n) k i) : i.val ≤ k*(r+1) := by
    induction h with
    | free f => rw [(row0 _).mp f]; omega
    | step a e p ih =>
      simp only [shift,mem_pairs] at p
      unfold stair at e
      rw [Nat.succ_mul]; omega
  have pos : 0 < t := (Nat.le_div_iff_mul_le (by omega : 0 < r+1)).mpr (by simp; omega)
  have l : Local (stair n r) (shift n) (t-1) := by
    apply local_intro v
    intro k i j lt h e
    have u := dist h
    have b := Nat.mul_le_mul_right (r+1) (show k+2 ≤ t by omega)
    have c : t*(r+1) ≤ n+r := Nat.div_mul_le_self _ _
    rw [Nat.add_mul, Nat.two_mul] at b
    unfold stair at e
    exact col (x := ⟨j.val+1,by omega⟩) (mem_pairs.mpr rfl)
  have z := (worst_gt (stair n r) (t-1)).mpr ⟨_,l,size⟩
  apply le_antisymm
  · simpa using (stair_surplus n r).bound
  · change (↑t : ℕ∞) ≤ _
    rw [show t = t-1+1 by omega]
    exact succ_le_enat z

end Matching
