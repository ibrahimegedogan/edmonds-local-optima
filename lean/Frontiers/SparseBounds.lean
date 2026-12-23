module
public import ClosedPart
public import Consequences
public import Mathlib.Combinatorics.SimpleGraph.Paths

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
namespace Sparse
variable {L R : Type} {G : Graph L R} {M N P : Edges L R} {n k d : ℕ} {x : L} {y : R}

theorem radius (v : Valid G M) (r : Reach G M n x) :
    ∃ u, u ∉ rows M ∧ Ball G (.inl u) (2*n) (.inl x) := by
  induction r with
  | free f => exact ⟨_,f,.start⟩
  | @step n _ _ _ _ e p ih =>
    obtain ⟨u,h,b⟩ := ih
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    exact ⟨u,h,.rl (.lr b e) (v.edge p)⟩

section
variable [Fintype L] [Fintype R]
def window (G : Graph L R) (M : Edges L R) (k : ℕ) :=
  M.filter fun p => p.2 ∉ freeR M ∧ ∃ u ∈ freeL M, Ball G (.inl u) (2*k-3) (.inr p.2)

theorem sameReach (v : Valid G M) (l : freeL M = freeL N)
    (eq : window G M k = window G N k) (r : Reach G M n x) (b : n < k) :
    Reach G N n x := by
  induction r with
  | free f => exact .free (free_l.mp (l ▸ free_l.mpr f))
  | @step n i j z r g p ih =>
    obtain ⟨u,h,t⟩ := radius v r
    have m : (z,j) ∈ window G M k := mem_filter.mpr
      ⟨p,fun q => free_r.mp q (col p),u,free_l.mpr h,(t.lr g).mono (by omega)⟩
    rw [eq] at m
    exact .step (ih (by omega)) g (mem_filter.mp m).1

theorem completion (v : Valid G M) (w : Valid G N) (l : freeL M = freeL N)
    (r : freeR M = freeR N) (eq : window G M k = window G N k) :
    Local G M k → Local G N k := by
  intro h
  apply local_intro w
  intro n u j b t g
  by_contra f
  have y : j ∉ cols M := free_r.mp (by rw [r]; exact free_r.mpr f)
  exact h.2 (((sameReach w l.symm eq.symm t b).hit v g y).mono b)

theorem LocalCompletion (v : Valid G M) (w : Valid G N) (l : freeL M = freeL N)
    (r : freeR M = freeR N) (eq : window G M k = window G N k) :
    Local G M k ↔ Local G N k :=
  ⟨completion v w l r eq,completion w v l.symm r.symm eq.symm⟩

omit [Fintype L] in
theorem overlap (g : NoFour G) (S : Finset L) (a : L) (h : a ∉ S) :
    ((univ.filter (G a)) ∩ neighbors G S).card ≤ S.card := by
  let I := (univ.filter (G a)) ∩ neighbors G S
  have q (j : R) (l : j ∈ I) : ∃ i ∈ S, G i j := nb.mp (mem_inter.mp l).2
  apply card_le_card_of_injOn (fun j => if p : j ∈ I then (q j p).choose else a)
  · intro j hj
    dsimp only
    rw [dite_eq_left (show j ∈ I from hj)]
    exact (q j hj).choose_spec.1
  intro u hu v hv e
  dsimp only at e
  rw [dite_eq_left (show u ∈ I from hu),dite_eq_left (show v ∈ I from hv)] at e
  have b := (q v hv).choose_spec.2
  rw [← e] at b
  exact (g (mem_filter.mp (mem_inter.mp hu).1).2 (mem_filter.mp (mem_inter.mp hv).1).2
    (q u hu).choose_spec.2 b).resolve_left (fun z => h (z.symm ▸ (q u hu).choose_spec.1))

omit [Fintype L] in
theorem expansion (g : NoFour G) (deg : ∀ i, d ≤ (univ.filter (G i)).card) (S : Finset L) :
    2*(S.card*d)+S.card ≤ 2*(neighbors G S).card + S.card*S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S h ih =>
    have eq : neighbors G (insert a S) = univ.filter (G a) ∪ neighbors G S := by
      ext j; simp
    have sizes := card_union_add_card_inter (univ.filter (G a)) (neighbors G S)
    have dup := overlap g S a h
    have da := deg a
    rw [card_insert_of_notMem h,eq,Nat.succ_mul S.card d,Nat.succ_mul S.card (S.card+1),
      Nat.mul_succ S.card S.card]
    omega

omit [Fintype L] in
theorem dense (g : NoFour G) (deg : ∀ i, d ≤ (univ.filter (G i)).card)
    {S : Finset L} (h : d ≤ S.card) : d*(d+1) ≤ 2*(neighbors G S).card := by
  obtain ⟨T,q,c⟩ := exists_subset_card_eq h
  have b := expansion g deg T
  rw [c] at b
  have s : neighbors G T ⊆ neighbors G S := by
    intro j hj
    obtain ⟨i,hi,e⟩ := nb.mp hj
    exact nb.mpr ⟨i,q hi,e⟩
  have := card_le_card s
  rw [Nat.mul_succ]
  omega

theorem C4FreeUpper (g : NoFour G) (pm : HasPerfect G)
    (dl : ∀ i, d ≤ (univ.filter (G i)).card)
    (dr : ∀ j, d ≤ (univ.filter (fun i => G i j)).card)
    (small : Fintype.card L ≤ d*(d+1)) : worst G ≤ 4 := by
  change _ ≤ (↑(4 : ℕ) : ℕ∞)
  rw [← not_lt,worst_gt]
  rintro ⟨M,h,c⟩
  have a := h.1.fr
  have b := h.1.fc
  rw [← pm.size.2] at b
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (freeL M).card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (freeR M).card by omega)
  have r : Reach G M 0 x := .free (free_l.mp hx)
  let A := univ.filter (G x)
  let B := univ.filter fun i => G i y
  let H : Graph R L := fun j i => G i j
  have turn : NoFour H := fun _ _ _ _ p q u v => (g p u q v).symm
  have l : A ⊆ cols M := by
    intro j l
    obtain ⟨u,p,_⟩ := h.cover r (mem_filter.mp l).2 (by omega)
    exact col p
  have q : B ⊆ rows M := by
    intro i hi
    by_contra f
    exact h.2 (((Reach.free (n := 0) f).hit h.1 (mem_filter.mp hi).2
      (free_r.mp hy)).mono (by omega))
  let T := pre M A
  let U := post M B
  have e := dense g dl (S := T) (by rw [show T.card = A.card from h.1.pre_size l]; exact dl _)
  have z := dense turn dr (S := U) (by rw [show U.card = B.card from h.1.post_size q]; exact dr _)
  have left (j : R) (p : j ∈ neighbors G T) : ∃ i, Reach G M 1 i ∧ G i j := by
    obtain ⟨i,t,f⟩ := nb.mp p
    obtain ⟨w,m,n⟩ := mem_pre.mp t
    exact ⟨i,.step r (mem_filter.mp m).2 n,f⟩
  have sat : neighbors G T ⊆ cols M := by
    intro j p
    obtain ⟨_,u,v⟩ := left j p
    obtain ⟨_,t,_⟩ := h.cover u v (by omega)
    exact col t
  have stop (i) (p : i ∈ neighbors H U) (u : Reach G M 2 i) : False := by
    obtain ⟨j,m,f⟩ := nb.mp p
    obtain ⟨w,g',n⟩ := mem_post.mp m
    exact h.2 ((Reach.step u f n).hit h.1 (mem_filter.mp g').2 (free_r.mp hy))
  have sat' : neighbors H U ⊆ rows M := by
    intro i p; by_contra u; exact stop i p (.free u)
  have dj : Disjoint (pre M (neighbors G T)) (neighbors H U) := by
    apply disjoint_left.mpr
    intro i hi p
    obtain ⟨j,t,f⟩ := mem_pre.mp hi
    obtain ⟨_,u,v⟩ := left j t
    exact stop i p (.step u v f)
  have size : (pre M (neighbors G T) ∪ neighbors H U).card ≤ (rows M).card :=
    card_le_card (union_subset pre_matched sat')
  rw [card_union_of_disjoint dj,h.1.pre_size sat,h.1.nr] at size
  omega

end

/-- The ordinary undirected graph on the disjoint union of the shores. -/
def underlying (G : Graph L R) : SimpleGraph (L ⊕ R) where
  Adj
    | .inl i, .inr j => G i j
    | .inr j, .inl i => G i j
    | _, _ => False
  symm := ⟨by rintro (i|i) (j|j) e <;> exact e⟩
  loopless := ⟨by rintro (i|i) e <;> exact e⟩

def HighGirth (G : Graph L R) (k : ℕ) :=
  ∀ u (p : (underlying G).Walk u u), p.IsCycle → 4*k-2 < p.length

theorem HighGirthUnique (g : HighGirth G k) {u v : L ⊕ R}
    {p q : (underlying G).Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (a : p.length ≤ 2*k-1) (b : q.length ≤ 2*k-1) : p = q := by
  by_contra ne
  obtain ⟨z,_,_,w,h,l⟩ := hp.exists_isCycle_length_le_add_of_ne hq ne
  have := g z w h
  omega

def reverseEdge (M : Edges L R) : L ⊕ R → L ⊕ R → Prop
  | .inr j, .inl i => (i,j) ∈ M
  | _, _ => False

/-- Vertices start at index zero. Edge number 2t+2 goes from column to row. -/
def EvenMatched (M : Edges L R) (p : (underlying G).Walk (.inl x) (.inr y)) :=
  ∀ t : ℕ, 2*t+2 ≤ p.length → reverseEdge M (p.getVert (2*t+1)) (p.getVert (2*t+2))

theorem twoMore {i : L} {j : R} (a : (underlying G).Adj (.inl x) (.inr j))
    (b : (underlying G).Adj (.inr j) (.inl i)) (p : (underlying G).Walk (.inl i) (.inr y)) :
    EvenMatched M (.cons a (.cons b p)) ↔ (i,j) ∈ M ∧ EvenMatched M p := by
  constructor
  · intro h
    refine ⟨by simpa [SimpleGraph.Walk.getVert,reverseEdge] using h 0 (by simp),?_⟩
    intro t l
    have z := h (t+1) (by simp only [SimpleGraph.Walk.length_cons]; omega)
    rw [Nat.mul_succ] at z
    exact z
  rintro ⟨e,h⟩ (_|t) l
  · simpa [SimpleGraph.Walk.getVert,reverseEdge] using e
  simp only [SimpleGraph.Walk.length_cons] at l
  rw [Nat.mul_succ]
  exact h t (by omega)

theorem supportBound (w : Walk G M x y d P) : P.card ≤ d := by
  induction w with
  | last => simp
  | step _ _ _ h => exact (card_insert_le _ _).trans (Nat.succ_le_succ h)

/-- The validity and size of the forward support give distinct rows and columns. -/
theorem toPath (v : Valid G M) (w : Walk G M x y d P) (s : Valid G P) (c : P.card = d) :
    ∃ p : (underlying G).Walk (.inl x) (.inr y), p.IsPath ∧ p.length+1 = 2*d ∧
      EvenMatched M p ∧ (∀ u, Sum.inl u ∈ p.support → u ∈ rows P) ∧
      (∀ j, Sum.inr j ∈ p.support → j ∈ cols P) := by
  induction w with
  | @last i j g =>
    have a : (underlying G).Adj (.inl i) (.inr j) := g
    refine ⟨.cons a .nil,.of_adj a,rfl,?_,?_,?_⟩
    · intro t b; simp at b
    · simp [rows]
    · simp [cols]
  | @step i j b u n Q g e w ih =>
    have prev : Q.card = n := by
      have le := supportBound w
      have := card_insert_le (i,b) Q
      omega
    have sv := s.sub (subset_insert _ _)
    have ri : i ∉ rows Q := by
      intro h
      have q := s.nr
      rw [rows,image_insert,insert_eq_of_mem (show (i,b).1 ∈ Q.image Prod.fst from h),
        ← rows,sv.nr,c] at q
      omega
    have cb : b ∉ cols Q := by
      intro h
      have q := s.nc
      rw [cols,image_insert,insert_eq_of_mem (show (i,b).2 ∈ Q.image Prod.snd from h),
        ← cols,sv.nc,c] at q
      omega
    obtain ⟨p,h,l,m,r,f⟩ := ih sv prev
    have a : (underlying G).Adj (.inl i) (.inr b) := g
    have z : (underlying G).Adj (.inr b) (.inl u) := v.edge e
    refine ⟨.cons a (.cons z p),?_,?_,(twoMore _ _ _).mpr ⟨e,m⟩,?_,?_⟩
    · exact (h.cons (h := z) (fun t => cb (f _ t))).cons (by
        simp only [SimpleGraph.Walk.support_cons,List.mem_cons,Sum.inl_ne_inr,false_or]
        exact fun t => ri (r _ t))
    · simp only [SimpleGraph.Walk.length_cons]; omega
    · intro x hx
      simp only [SimpleGraph.Walk.support_cons,List.mem_cons,Sum.inl.injEq,Sum.inl_ne_inr,
        false_or] at hx
      rw [rows,image_insert,mem_insert]
      exact hx.imp_right (r x)
    · intro y hy
      simp only [SimpleGraph.Walk.support_cons,List.mem_cons,Sum.inr.injEq,Sum.inr_ne_inl,
        false_or] at hy
      rw [cols,image_insert,mem_insert]
      exact hy.imp_right (f y)

theorem fromPath (p : (underlying G).Walk (.inl x) (.inr y))
    (l : p.length+1 ≤ 2*k) (m : EvenMatched M p) :
    ∃ d P, d ≤ k ∧ Walk G M x y d P := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    cases p with
    | @cons _ u _ a p =>
      cases u with
      | inl => exact False.elim a
      | inr j =>
        cases p with
        | nil => exact ⟨_,_,by omega,.last a⟩
        | @cons _ u _ b p =>
          cases u with
          | inr => exact False.elim b
          | inl i =>
            simp only [SimpleGraph.Walk.length_cons] at l
            obtain ⟨e,t⟩ := (twoMore a b p).mp m
            obtain ⟨d,Q,h,w⟩ := ih p (by omega) t
            exact ⟨d+1,_,by omega,.step a e w⟩


theorem pathCriterion (v : Valid G M)
    (fx : ∀ u, u ∉ rows M ↔ u = x) (fy : ∀ j, j ∉ cols M ↔ j = y) :
    ell G M ≤ ↑k ↔ ∃ p : (underlying G).Walk (.inl x) (.inr y),
      p.IsPath ∧ p.length ≤ 2*k-1 ∧ EvenMatched M p := by
  rw [ell_le]
  constructor
  · rintro ⟨u,j,d,P,b,h,l,w,s,c,_⟩
    rw [(fx _).mp h,(fy _).mp l] at w
    obtain ⟨p,t,q,r,_⟩ := toPath v w s c
    exact ⟨p,t,by omega,r⟩
  rintro ⟨p,_,l,m⟩
  have pos : 0 < p.length := by cases p; simp
  obtain ⟨d,Q,b,w⟩ := fromPath (k := k) p (by omega) m
  exact short_walk v ((fx _).mpr rfl) ((fy _).mpr rfl) w b

/-- Applies also to a single edge, when no even position is available. -/
theorem missingEven (g : HighGirth G k) (v : Valid G M)
    (fx : ∀ u, u ∉ rows M ↔ u = x) (fy : ∀ j, j ∉ cols M ↔ j = y)
    (p : (underlying G).Walk (.inl x) (.inr y)) (hp : p.IsPath) (l : p.length ≤ 2*k-1) :
    (k : ℕ∞) < ell G M ↔ ∃ t : ℕ, 2*t+2 ≤ p.length ∧
      ¬ reverseEdge M (p.getVert (2*t+1)) (p.getVert (2*t+2)) := by
  rw [← not_le,pathCriterion v fx fy]
  constructor
  · intro z
    by_contra! h
    exact z ⟨p,hp,l,h⟩
  rintro ⟨t,h,b⟩ ⟨q,hq,u,e⟩
  rw [HighGirthUnique g hq hp u l] at e
  exact b (e t h)

theorem noShortPath (v : Valid G M)
    (fx : ∀ u, u ∉ rows M ↔ u = x) (fy : ∀ j, j ∉ cols M ↔ j = y)
    (h : ∀ p : (underlying G).Walk (.inl x) (.inr y), p.IsPath → 2*k-1 < p.length) :
    (k : ℕ∞) < ell G M := by
  rw [← not_le,pathCriterion v fx fy]
  exact fun ⟨p,hp,l,_⟩ => (h p hp).not_ge l

end Sparse
end Matching
