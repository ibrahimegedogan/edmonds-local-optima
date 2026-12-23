module
public import BColoring

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching

/-- Undirected distance at most n, allowing unused budget. -/
inductive Ball {L R : Type} (G : Graph L R) (x : L ⊕ R) : ℕ → L ⊕ R → Prop
  | start {n} : Ball G x n x
  | lr {i j n} : Ball G x n (.inl i) → G i j → Ball G x (n+1) (.inr j)
  | rl {i j n} : Ball G x n (.inr j) → G i j → Ball G x (n+1) (.inl i)

theorem Ball.mono {L R : Type} {G : Graph L R} {x y : L ⊕ R} {n m : ℕ}
    (b : Ball G x n y) (l : n ≤ m) : Ball G x m y := by
  induction b generalizing m with
  | start => exact .start
  | lr _ g ih => cases m with
    | zero => omega
    | succ m => exact .lr (ih (by omega)) g
  | rl _ g ih => cases m with
    | zero => omega
    | succ m => exact .rl (ih (by omega)) g

namespace Ports
variable {V : Type} {G : Graph V V} {M N : Edges V V} {i j u v : V} {C S : Finset V}
variable {n k : ℕ}

/-- PM coordinates. Index i denotes the two ends of the i-th edge of the given PM. -/
def Diagonal (G : Graph V V) := ∀ i, G i i
def Closed (G : Graph V V) (C : Finset V) := ∀ ⦃i j⦄, i ∈ C → G i j → j ∈ C
inductive Arc (G : Graph V V) (j : V) : V → Prop
  | root : Arc G j j
  | next {i l} : Arc G j i → G i l → Arc G j l
def region [Fintype V] (G : Graph V V) (j : V) := univ.filter (Arc G j)
theorem inside [Fintype V] : i ∈ region G j ↔ Arc G j i := by simp [region]
theorem closed [Fintype V] (G : Graph V V) (j : V) : Closed G (region G j) :=
  fun _ _ h g => inside.mpr (.next (inside.mp h) g)

structure Defect (G : Graph V V) (M : Edges V V) (C : Finset V) (i j : V) : Prop where
  left : i ∈ C
  right : j ∈ C
  block : Block G M (C.erase i) (C.erase j)

theorem Defect.rowAt (h : Defect G M C i j) : u ∈ rows M ↔ u ≠ i ∧ u ∈ C :=
  by rw [h.block.2.1,mem_erase]
theorem Defect.colAt (h : Defect G M C i j) : v ∈ cols M ↔ v ≠ j ∧ v ∈ C :=
  by rw [h.block.2.2,mem_erase]

theorem mates (h : Defect G M S i j) (sub : C ⊆ S) (cl : Closed G C) :
    post M (C.erase i) ⊆ C.erase j ∧ (post M (C.erase i)).card = (C.erase i).card := by
  constructor
  · intro v hv
    obtain ⟨u,hu,e⟩ := mem_post.mp hv
    exact mem_erase.mpr ⟨(h.colAt.mp (col e)).1,cl (mem_erase.mp hu).2 (h.block.1.edge e)⟩
  · exact h.block.1.post_size fun u hu => h.rowAt.mpr
      ⟨(mem_erase.mp hu).1,sub (mem_erase.mp hu).2⟩

theorem noCross (h : Defect G M S i j) (sub : C ⊆ S) (cl : Closed G C)
    (both : i ∈ C ↔ j ∈ C) (e : (u,v) ∈ M) : u ∈ C ↔ v ∈ C := by
  refine ⟨fun hu => cl hu (h.block.1.edge e),fun hv => ?_⟩
  obtain ⟨s,c⟩ := mates h sub cl
  have eq : post M (C.erase i) = C.erase j := by
    apply eq_of_subset_of_card_le s
    rw [c]
    by_cases b : i ∈ C
    · rw [card_erase_of_mem b,card_erase_of_mem (both.mp b)]
    rw [erase_eq_of_notMem b]; exact card_erase_le
  have t : v ∈ post M (C.erase i) := by
    rw [eq]; exact mem_erase.mpr ⟨(h.colAt.mp (col e)).1,hv⟩
  obtain ⟨x,hx,p⟩ := mem_post.mp t
  rw [h.block.1.right e p]
  exact (mem_erase.mp hx).2

def restrict (M : Edges V V) (C : Finset V) := M.filter fun p => p.1 ∈ C ∧ p.2 ∈ C
theorem restricted : (u,v) ∈ restrict M C ↔ (u,v) ∈ M ∧ u ∈ C ∧ v ∈ C := mem_filter

theorem pieces (h : Defect G M S i j) (sub : C ⊆ S)
    (cross : ∀ ⦃u v⦄, (u,v) ∈ M → (u ∈ C ↔ v ∈ C)) :
    Block G (restrict M C) (C.erase i) (C.erase j) := by
  refine ⟨h.block.1.sub (filter_subset _ _),?_,?_⟩
  · ext x
    constructor
    · intro a
      obtain ⟨y,p⟩ := mem_rows.mp a
      exact mem_erase.mpr ⟨(h.rowAt.mp (row (restricted.mp p).1)).1,(restricted.mp p).2.1⟩
    · intro a
      obtain ⟨b,c⟩ := mem_erase.mp a
      obtain ⟨y,p⟩ := mem_rows.mp (h.rowAt.mpr ⟨b,sub c⟩)
      exact row (restricted.mpr ⟨p,c,(cross p).mp c⟩)
  · ext y
    constructor
    · intro a
      obtain ⟨x,p⟩ := mem_cols.mp a
      exact mem_erase.mpr ⟨(h.colAt.mp (col (restricted.mp p).1)).1,(restricted.mp p).2.2⟩
    · intro a
      obtain ⟨b,c⟩ := mem_erase.mp a
      obtain ⟨x,p⟩ := mem_cols.mp (h.colAt.mpr ⟨b,sub c⟩)
      exact col (restricted.mpr ⟨p,(cross p).mpr c,c⟩)

/-- The interior vertices are ends of edges of M. Thus for a block on C this
    is exactly the walk cost in the induced subgraph with the specified ends. -/
def trip (G : Graph V V) (M : Edges V V) (i j : V) (n : ℕ) :=
  ∃ P, Walk G M i j n P
def cost (G : Graph V V) (M : Edges V V) (i j : V) : ℕ∞ :=
  if h : ∃ n, trip G M i j n then ↑(Nat.find h) else ⊤

theorem upper (t : trip G M i j n) : cost G M i j ≤ ↑n := by
  have h : ∃ d, trip G M i j d := ⟨_,t⟩
  rw [cost,dite_eq_left h,ENat.natCast_le_natCast]
  exact Nat.find_min' h t

theorem lower {b : ℕ∞} (l : ∀ n, trip G M i j n → b ≤ ↑n) : b ≤ cost G M i j := by
  unfold cost
  split
  next h => exact l _ (Nat.find_spec h)
  exact le_top

theorem subTrip (sub : M ⊆ N) (t : trip G M i j n) : trip G N i j n := by
  obtain ⟨_,w⟩ := t
  induction w with
  | last g => exact ⟨_,.last g⟩
  | step e p _ ih => obtain ⟨_,u⟩ := ih; exact ⟨_,.step e (sub p) u⟩

theorem preserve (cl : Closed G C) (hi : i ∈ C)
    (cross : ∀ ⦃u v⦄, (u,v) ∈ M → (u ∈ C ↔ v ∈ C)) :
    cost G M i j = cost G (restrict M C) i j := by
  apply le_antisymm (lower fun _ t => upper (subTrip (filter_subset _ _) t))
  apply lower
  rintro n ⟨_,w⟩
  apply upper
  induction w with
  | last g => exact ⟨_,.last g⟩
  | step g p _ ih =>
    have r := cl hi g
    have l := (cross p).mpr r
    obtain ⟨_,t⟩ := ih l
    exact ⟨_,.step g (restricted.mpr ⟨p,l,r⟩) t⟩

variable [Fintype V]
theorem Defect.exposed (h : Defect G M univ i j) :
    (∀ u, u ∉ rows M ↔ u = i) ∧ (∀ v, v ∉ cols M ↔ v = j) := by
  constructor
  · intro u; rw [h.rowAt]; simp
  · intro v; rw [h.colAt]; simp

theorem Defect.globalCost (h : Defect G M univ i j) : ell G M = cost G M i j := by
  apply le_antisymm
  · apply lower
    rintro n ⟨_,w⟩
    exact ell_le.mpr (short_walk h.block.1 ((h.exposed.1 _).mpr rfl)
      ((h.exposed.2 _).mpr rfl) w le_rfl)
  unfold ell
  split
  next t =>
    obtain ⟨x,y,d,P,l,fx,fy,w,_⟩ := Nat.find_spec t
    rw [(h.exposed.1 _).mp fx,(h.exposed.2 _).mp fy] at w
    exact (upper ⟨P,w⟩).trans (ENat.natCast_le_natCast.mpr l)
  exact le_top

/-- Both shores of the induced graph have type C. -/
def induced (G : Graph V V) (C : Finset V) : Graph ↥C ↥C := fun u v => G u.val v.val
def internal (M : Edges V V) (C : Finset V) : Edges ↥C ↥C :=
  univ.filter fun p => (p.1.val,p.2.val) ∈ M

omit [Fintype V] in
theorem internalMem {u v : ↥C} : (u,v) ∈ internal M C ↔ (u.val,v.val) ∈ M := by
  simp [internal]

omit [Fintype V] in
theorem Defect.internalTrip (h : Defect G M C i j) {a b : V} (ha : a ∈ C) (hb : b ∈ C)
    (t : trip G M a b n) :
    trip (induced G C) (internal M C) ⟨a,ha⟩ ⟨b,hb⟩ n := by
  obtain ⟨_,w⟩ := t
  induction w with
  | last g => exact ⟨_,.last g⟩
  | @step x _ b _ _ _ e p _ ih =>
    obtain ⟨_,w⟩ := ih (h.rowAt.mp (row p)).2 hb
    have g : induced G C ⟨x,ha⟩ ⟨b,(h.colAt.mp (col p)).2⟩ := e
    exact ⟨_,.step g (internalMem.mpr p) w⟩

omit [Fintype V] in
theorem Defect.inducedBlock (h : Defect G M C i j) :
    Defect (induced G C) (internal M C) univ ⟨i,h.left⟩ ⟨j,h.right⟩ := by
  refine ⟨mem_univ _,mem_univ _,⟨?_,?_,?_⟩,?_,?_⟩
  · exact fun _ _ p => h.block.1.edge (internalMem.mp p)
  · exact fun _ _ _ p q => Subtype.ext (h.block.1.left (internalMem.mp p) (internalMem.mp q))
  · exact fun _ _ _ p q => Subtype.ext (h.block.1.right (internalMem.mp p) (internalMem.mp q))
  · ext u
    simp only [mem_rows,mem_erase]
    constructor
    · rintro ⟨v,e⟩
      exact ⟨fun l => (h.rowAt.mp (row (internalMem.mp e))).1 (congrArg Subtype.val l),mem_univ _⟩
    intro t
    obtain ⟨v,e⟩ := mem_rows.mp (h.rowAt.mpr ⟨fun l => t.1 (Subtype.ext l),u.property⟩)
    exact ⟨⟨v,(h.colAt.mp (col e)).2⟩,internalMem.mpr e⟩
  · ext v
    simp only [mem_cols,mem_erase]
    constructor
    · rintro ⟨u,e⟩
      exact ⟨fun l => (h.colAt.mp (col (internalMem.mp e))).1 (congrArg Subtype.val l),mem_univ _⟩
    intro t
    obtain ⟨u,e⟩ := mem_cols.mp (h.colAt.mpr ⟨fun l => t.1 (Subtype.ext l),v.property⟩)
    exact ⟨⟨u,(h.rowAt.mp (row e)).2⟩,internalMem.mpr e⟩

omit [Fintype V] in
/-- The sum in component transfer uses the baseline repair cost on each induced graph. -/
theorem Defect.inducedCost (h : Defect G M C i j) :
    cost G M i j = ell (induced G C) (internal M C) := by
  rw [h.inducedBlock.globalCost]
  refine le_antisymm (lower ?_) (lower fun _ t => upper (h.internalTrip h.left h.right t))
  rintro n ⟨_,w⟩
  apply upper
  suffices ∀ (u v : ↥C) (P : Edges ↥C ↥C), Walk (induced G C) (internal M C) u v n P →
      trip G M u.val v.val n from this _ _ _ w
  clear w
  intro u v P r
  induction r with
  | last g => exact ⟨_,.last g⟩
  | step e p _ ih =>
    obtain ⟨_,s⟩ := ih
    exact ⟨_,.step e (internalMem.mp p) s⟩

theorem feasible (pm : Diagonal G) :
    (∃ M, Defect G M univ i j) ↔ i ∈ region G j := by
  have hj : j ∈ region G j := inside.mpr .root
  constructor
  · rintro ⟨M,h⟩
    obtain ⟨s,c⟩ := mates h (subset_univ _) (closed G j)
    have l := card_le_card s
    by_contra z
    rw [c,erase_eq_of_notMem z,card_erase_of_mem hj] at l
    have := card_pos.mpr (show (region G j).Nonempty from ⟨_,hj⟩)
    omega
  · intro r
    suffices ∃ M, Block G M (univ.erase i) (univ.erase j) by
      obtain ⟨M,m⟩ := this
      exact ⟨M,mem_univ _,mem_univ _,m⟩
    apply hall (by simp)
    intro S sub
    have diag : S ⊆ neighbors G S := fun u h => nb.mpr ⟨_,h,pm u⟩
    by_cases b : j ∈ S
    · have exit : ∃ u ∈ S, ∃ v, G u v ∧ v ∉ S := by
        by_contra! z
        have all : ∀ v, Arc G j v → v ∈ S := by
          intro v t
          induction t with
          | root => exact b
          | next _ e ih => exact z _ ih _ e
        exact (mem_erase.mp (sub (all _ (inside.mp r)))).1 rfl
      obtain ⟨u,hu,v,e,hv⟩ := exit
      have s : insert v (S.erase j) ⊆ neighbors G S ∩ univ.erase j := by
        intro x hx
        rcases mem_insert.mp hx with rfl|h
        · exact mem_inter.mpr ⟨nb.mpr ⟨u,hu,e⟩,mem_erase.mpr ⟨fun q => hv (q ▸ b),mem_univ _⟩⟩
        exact mem_inter.mpr ⟨diag (mem_erase.mp h).2,mem_erase.mpr ⟨(mem_erase.mp h).1,mem_univ _⟩⟩
      have l := card_le_card s
      rw [card_insert_of_notMem (fun h => hv (mem_erase.mp h).2),card_erase_of_mem b] at l
      omega
    · exact card_le_card fun u hu => mem_inter.mpr ⟨diag hu,mem_erase.mpr
        ⟨fun q => b (q ▸ hu),mem_univ _⟩⟩

theorem localization (h : Defect G M univ i j) (cl : Closed G C) (hi : i ∈ C) (hj : j ∈ C) :
    Defect G (restrict M C) C i j ∧ ell G M = cost G (restrict M C) i j := by
  have cross : ∀ ⦃u v⦄, (u,v) ∈ M → (u ∈ C ↔ v ∈ C) :=
    fun _ _ => noCross h (subset_univ C) cl (iff_of_true hi hj)
  exact ⟨⟨hi,hj,pieces h (subset_univ C) cross⟩,h.globalCost.trans (preserve cl hi cross)⟩

omit [Fintype V] in
theorem fill (pm : Diagonal G) (sub : C ⊆ S) (h : Defect G N C i j) :
    ∃ M, Defect G M S i j ∧ restrict M C = N := by
  let B := S \ C
  let P := B.image fun u => (u,u)
  have mem (u v : V) : (u,v) ∈ P ↔ u ∈ B ∧ u = v := by simp [P]; grind
  have p : Block G P B B := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · intro u v m; rw [← ((mem u v).mp m).2]; exact pm _
    · intro u v w e f; exact ((mem _ _).mp e).2.symm.trans ((mem _ _).mp f).2
    · intro v u w e f; exact ((mem _ _).mp e).2.trans ((mem _ _).mp f).2.symm
    · ext u; simp [mem,B]
    · ext v; simp [mem,B]
  have dj (x : V) : Disjoint (C.erase x) B :=
    disjoint_left.mpr fun _ f g => (mem_sdiff.mp g).2 (mem_erase.mp f).2
  have b := h.block.merge p (dj _) (dj _)
  have e (u : V) (hu : u ∈ C) : C.erase u ∪ B = S.erase u := by
    ext x; simp only [B,mem_erase,mem_union,mem_sdiff]; grind
  rw [e i h.left,e j h.right] at b
  refine ⟨_,⟨sub h.left,sub h.right,b⟩,?_⟩
  ext ⟨u,v⟩
  rw [restricted,mem_union,mem]
  exact ⟨fun t => t.1.resolve_right fun g => (mem_sdiff.mp g.1).2 t.2.1,
    fun f => ⟨Or.inl f,(h.rowAt.mp (row f)).2,(h.colAt.mp (col f)).2⟩⟩

theorem extend (pm : Diagonal G) (cl : Closed G C) (h : Defect G N C i j) :
    ∃ M, Defect G M univ i j ∧ restrict M C = N ∧ ell G M = cost G N i j := by
  obtain ⟨_,d,eq⟩ := fill pm (subset_univ C) h
  exact ⟨_,d,eq,by rw [(localization d cl h.left h.right).2,eq]⟩

/-- Equality of all attainable costs, including nonoptimal choices on either side. -/
theorem sameCosts (pm : Diagonal G) (cl : Closed G C) (hi : i ∈ C) (hj : j ∈ C) (z : ℕ∞) :
    (∃ M, Defect G M univ i j ∧ ell G M = z) ↔
      ∃ N, Defect G N C i j ∧ ell (induced G C) (internal N C) = z := by
  constructor
  · rintro ⟨M,h,rfl⟩
    obtain ⟨q,e⟩ := localization h cl hi hj
    exact ⟨_,q,(e.trans q.inducedCost).symm⟩
  rintro ⟨N,h,rfl⟩
  obtain ⟨M,m,_,e⟩ := extend pm cl h
  exact ⟨_,m,e.trans h.inducedCost⟩

omit [Fintype V] in
theorem distance {P : Edges V V} (m : Valid G M) (w : Walk G M i j n P) :
    Ball G (.inr j) (2*n-1) (.inl i) := by
  induction w with
  | last e => exact .rl .start e
  | @step i j b z n P e p t ih =>
    have l : 0 < n := by cases t <;> omega
    rw [show 2*(n+1)-1 = (2*n-1)+1+1 by omega]
    exact .rl (.lr ih (m.edge p)) e

theorem alternative (pm : Diagonal G) (j : V) (k : ℕ) (hk : 0 < k) :
    (∃ i ∈ region G j, ¬ Ball G (.inr j) (2*k-1) (.inl i) ∧
       ∃ M, Defect G M univ i j ∧ (k : ℕ∞) < ell G M) ∨
    (∀ i ∈ region G j, Ball G (.inr j) (2*k) (.inl i) ∧ Ball G (.inr j) (2*k) (.inr i)) := by
  by_cases b : ∀ i ∈ region G j, Ball G (.inr j) (2*k-1) (.inl i)
  · right
    intro i h
    exact ⟨(b i h).mono (by omega),((b i h).lr (pm i)).mono (by omega)⟩
  push Not at b
  obtain ⟨i,hi,t⟩ := b
  obtain ⟨M,h⟩ := (feasible pm).mpr hi
  refine Or.inl ⟨i,hi,t,M,h,?_⟩
  rw [← not_le,ell_le]
  rintro ⟨x,y,d,P,l,fx,fy,w,_⟩
  rw [(h.exposed.1 _).mp fx,(h.exposed.2 _).mp fy] at w
  exact t ((distance h.block.1 w).mono (by omega))

end Ports
end Matching
