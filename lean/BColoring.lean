module
public import Subdivision

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
variable {L R : Type} [Fintype L] [Fintype R]
variable {G : Graph L R} {M N : Edges L R} {j k d : ℕ}

open Colors

def pre (M : Edges L R) (Y : Finset R) := rows (M.filter fun e => e.2 ∈ Y)
def post (M : Edges L R) (X : Finset L) := cols (M.filter fun e => e.1 ∈ X)

section
omit [Fintype L] [Fintype R]
variable {X : Finset L} {Y : Finset R} {x : L} {y : R}
theorem mem_pre : x ∈ pre M Y ↔ ∃ j ∈ Y, (x,j) ∈ M := by
  simp [pre,mem_filter,and_comm]
theorem mem_post : y ∈ post M X ↔ ∃ i ∈ X, (i,y) ∈ M := by
  simp [post,mem_filter,and_comm]
theorem pre_matched : pre M Y ⊆ rows M := by
  intro i h
  obtain ⟨_,_,p⟩ := mem_pre.mp h
  exact row p
theorem post_matched : post M X ⊆ cols M := by
  intro i h
  obtain ⟨_,_,p⟩ := mem_post.mp h
  exact col p
theorem Valid.pre_size (v : Valid G M) (s : Y ⊆ cols M) : (pre M Y).card = Y.card := by
  let B := M.filter fun e => e.2 ∈ Y
  have a : Valid G B := v.sub (filter_subset _ _)
  have e : cols B = Y := by
    ext y
    constructor
    · intro h
      obtain ⟨_,p⟩ := mem_cols.mp h
      exact (mem_filter.mp p).2
    · intro h
      obtain ⟨x,p⟩ := mem_cols.mp (s h)
      exact col (x := x) (mem_filter.mpr ⟨p,h⟩)
  exact a.nr.trans (a.nc.symm.trans (congrArg card e))
theorem Valid.post_size (v : Valid G M) (s : X ⊆ rows M) : (post M X).card = X.card := by
  let B := M.filter fun e => e.1 ∈ X
  have a : Valid G B := v.sub (filter_subset _ _)
  have e : rows B = X := by
    ext x
    constructor
    · intro h
      obtain ⟨_,p⟩ := mem_rows.mp h
      exact (mem_filter.mp p).2
    · intro h
      obtain ⟨y,p⟩ := mem_rows.mp (s h)
      exact row (y := y) (mem_filter.mpr ⟨p,h⟩)
  exact a.nc.trans (a.nr.symm.trans (congrArg card e))
end

omit [Fintype L] [Fintype R] in
theorem Block.combine {X Z : Finset L} {Y W : Finset R}
    (b : Block G M X Y) (c : Block G N Z W) (l : Disjoint X Z) (r : Disjoint Y W) :
    ∃ H, Block G H (X ∪ Z) (Y ∪ W) ∧ M ⊆ H ∧ N ⊆ H :=
  ⟨_,b.merge c l r,subset_union_left,subset_union_right⟩

namespace Equality
abbrev Left (h : ℕ) := Unit ⊕ (Fin h ⊕ Fin h)
abbrev Right (h p : ℕ) := Fin p ⊕ (Fin h ⊕ Fin h)
variable {h p : ℕ} {A : Board h}
def graph (A : Board h) (p : ℕ) : Graph (Left h) (Right h p)
  | .inl _,.inl _ => True
  | .inl _,.inr _ => False
  | .inr (.inl i),.inr (.inl j) => ¬ A i j
  | .inr _,_ => True

def special (h : ℕ) : Left h := .inl ()
def dat (I : Finset (Fin h)) : Finset (Left h) := embedR Unit (embedL (Fin h) I)
def uni (h : ℕ) : Finset (Left h) := embedR Unit (embedR (Fin h) univ)
def Q (h p : ℕ) : Finset (Right h p) := embedL (Fin h ⊕ Fin h) univ
def B (p : ℕ) (J : Finset (Fin h)) : Finset (Right h p) := embedR (Fin p) (embedL (Fin h) J)
def D (h p : ℕ) : Finset (Right h p) := embedR (Fin p) (embedR (Fin h) univ)
@[simp] theorem left_size (h : ℕ) : Fintype.card (Left h) = 2*h+1 := by simp [Left]; omega
@[simp] theorem right_size (h p : ℕ) : Fintype.card (Right h p) = 2*h+p := by simp [Right]; omega

theorem maximum_size (A : Board h) (hp : 1 ≤ p) : nu (graph A p) = 2*h+1 := by
  let y : Right h p := .inl ⟨0,hp⟩
  obtain ⟨S,s⟩ := box (G := graph A p) (X := {special h}) (Y := {y}) (by simp)
    (by simp [y,special,graph])
  obtain ⟨T,t⟩ := box (G := graph A p) (X := dat univ) (Y := D h p)
    (by simp [dat,D]) (by
      rintro (x|i|u) a (j|b|d) c <;> simp [dat,D,graph] at *)
  obtain ⟨U,u⟩ := box (G := graph A p) (X := uni h) (Y := B p univ)
    (by simp [uni,B]) (by
      rintro (x|i|u) a (j|b|d) c <;> simp [uni,B,graph] at *)
  have w := t.merge u (by apply disjoint_left.mpr; rintro (x|i|l) <;> simp [dat,uni])
    (by apply disjoint_left.mpr; rintro (q|b|d) <;> simp [D,B])
  have m := s.merge w (by simp [special,dat,uni]) (by simp [y,B,D])
  have e := Eq.trans m.2.1 (c := univ) (by
    ext (x|i|l) <;> simp [special,dat,uni])
  have a := m.1.le
  rw [← m.1.nr,e,card_univ,left_size] at a
  obtain ⟨N,v,c⟩ := maximum (graph A p)
  have f := v.fr
  rw [left_size] at f
  omega

theorem deficiency (A : Board h) (hp : 1 ≤ p) : delta (graph A p) = p-1 := by
  rw [delta,total,maximum_size A hp,left_size,right_size]
  omega

variable {H : Edges (Left h) (Right h p)}

theorem reverse (v : Local (graph A p) H 2) (hp : 1 ≤ p)
    (lt : H.card < 2*h+1) : H.card = 2*h ∧ Square A p := by
  have l := v.1.fr
  have r := v.1.fc
  rw [left_size] at l
  rw [right_size] at r
  obtain ⟨y,fy⟩ := card_pos.mp (show 0 < (freeR H).card by omega)
  have miss : ∀ i, Reach (graph A p) H 1 i → ∀ j ∈ freeR H, ¬ graph A p i j :=
    fun i a b f e => v.2 (a.hit v.1 e (free_r.mp f))
  have notu (i : Fin h) : ¬ Reach (graph A p) H 1 (.inr (.inr i)) :=
    fun a => miss _ a _ fy (by rcases y with _|_|_ <;> trivial)
  have only : freeL H ⊆ {special h} := by
    rintro (x|i|u) a
    · simp [special]
    · have reach : Reach (graph A p) H 0 (.inr (.inl i)) := .free (free_l.mp a)
      have sub : D h p ⊆ cols H := by
        rintro (q|b|d) t <;> simp [D] at t
        obtain ⟨_,m,_⟩ := v.cover reach (y := .inr (.inr d)) (by trivial) (by omega)
        exact col m
      have s : pre H (D h p) ⊆ dat univ := by
        intro z hz
        obtain ⟨w,t,m⟩ := mem_pre.mp hz
        rcases w with q|b|d <;> simp [D] at t
        have g := v.1.edge m
        have r' : Reach (graph A p) H 1 z := .step reach (by trivial) m
        rcases z with x|t|u
        · exact False.elim g
        · simp [dat]
        · exact (notu u r').elim
      have e := eq_of_subset_of_card_le s (by rw [v.1.pre_size sub]; simp [dat,D])
      exact (free_l.mp a (pre_matched (Y := D h p) (by rw [e]; simp [dat]))).elim
    · exact (notu u (.free (free_l.mp a))).elim
  have ne : (freeL H).Nonempty := card_pos.mp (by omega)
  have eq := eq_of_subset_of_card_le only (by rw [card_singleton]; exact card_pos.mpr ne)
  rw [eq,card_singleton] at l
  have fx : special h ∉ rows H := free_l.mp (eq.symm ▸ mem_singleton_self _)
  have rx : Reach (graph A p) H 0 (special h) := .free fx
  have sub : Q h p ⊆ cols H := by
    rintro (q|b|d) t <;> simp [Q] at t
    obtain ⟨_,m,_⟩ := v.cover rx (y := .inl q) (by trivial) (by omega)
    exact col m
  have allr : ∀ i ∈ pre H (Q h p), Reach (graph A p) H 1 i := by
    intro i hi
    obtain ⟨j,t,m⟩ := mem_pre.mp hi
    rcases j with q|b|d <;> simp [Q] at t
    exact .step rx (by trivial) m
  let I := pre H (Q h p)
  have ci : I.card = p := by rw [v.1.pre_size sub]; simp [Q]
  have f1 : ∀ x, Sum.inl x ∉ I := fun x a => fx (pre_matched a)
  have f2 : ∀ i, Sum.inr i ∉ rights I := fun i a => notu i (allr _ (in_rights.mp a))
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (lefts (rights I)).card by
    rw [restrict_left f2,← show I.card = (rights I).card by
      have z : lefts I = ∅ := by ext; simp [f1]
      simpa [z] using split_card I]; omega)
  have g1 : ∀ q, Sum.inl q ∉ freeR H := fun q a => free_r.mp a (sub (by simp [Q]))
  have g2 : ∀ b, Sum.inr b ∉ rights (freeR H) := fun b a =>
    miss _ (allr _ (in_rights.mp (in_lefts.mp hi))) _ (in_rights.mp a) (by trivial)
  refine ⟨by omega,lefts (rights I),lefts (rights (freeR H)),?_,?_,?_⟩
  · have z : lefts I = ∅ := by ext; simp [f1]
    have := split_card I
    rw [z,card_empty] at this
    rw [restrict_left f2]
    omega
  · have z : lefts (freeR H) = ∅ := by ext; simp [g1]
    have := split_card (freeR H)
    rw [z,card_empty] at this
    rw [restrict_left g2]
    omega
  · intro i a j b
    exact not_not.mp (miss _ (allr _ (in_rights.mp (in_lefts.mp a))) _
      (in_rights.mp (in_lefts.mp b)))

theorem forward (s : Square A p) : ∃ H, Local (graph A p) H 2 ∧ H.card = 2*h := by
  obtain ⟨I,J,a,b,hij⟩ := s
  obtain ⟨M,m⟩ := box (G := graph A p) (X := dat I) (Y := Q h p)
    (by simp [dat,Q,a]) (by
      rintro (x|i|u) l (q|j|d) r <;> simp [dat,Q,graph] at *)
  let X := dat (univ \ I) ∪ uni h
  let Y := B p (univ \ J) ∪ D h p
  have eq : X.card = Y.card := by
    have dl : Disjoint (dat (univ \ I)) (uni h) := by
      apply disjoint_left.mpr; rintro (x|i|u) <;> simp [dat,uni]
    have dr : Disjoint (B p (univ \ J)) (D h p) := by
      apply disjoint_left.mpr; rintro (q|i|u) <;> simp [B,D]
    unfold X Y
    rw [card_union_of_disjoint dl,card_union_of_disjoint dr]
    simp [dat,uni,B,D,card_sdiff,a,b]
  have le : (X \ uni h).card ≤ (Y ∩ D h p).card := by
    have l : X \ uni h ⊆ dat (univ \ I) := by
      intro x p
      exact (mem_union.mp (mem_sdiff.mp p).1).resolve_right (mem_sdiff.mp p).2
    have r : D h p ⊆ Y ∩ D h p := fun _ t => mem_inter.mpr ⟨mem_union_right _ t,t⟩
    exact (card_le_card l).trans (le_trans (by simp [dat,D,card_sdiff]) (card_le_card r))
  obtain ⟨N,n⟩ := full_block (G := graph A p) (P := uni h) (Q := D h p) eq le
    (by rintro (x|i|u) l (q|j|d) r t <;> simp [X,dat,uni,D,graph] at l t ⊢)
  obtain ⟨H,w,sub,_⟩ := m.combine n
    (by apply disjoint_left.mpr; rintro (x|i|u) <;> simp [X,dat,uni])
    (by apply disjoint_left.mpr; rintro (q|i|u) <;> simp [Y,Q,B,D])
  have free : freeL H = {special h} := by
    rw [freeL,w.2.1]; ext (x|i|u) <;> simp [special,X,dat,uni]
  have right : freeR H = B p J := by
    rw [freeR,w.2.2]; ext (q|j|d) <;> simp [Y,Q,D,B]
  have done' : ∀ {H : Edges (Left h) (Right h p)}, Valid (graph A p) H →
      freeL H = {special h} → freeR H = B p J → M ⊆ H →
      Local (graph A p) H 2 ∧ H.card = 2*h := by
    intro H v l r sub
    have c := v.fr
    rw [l,card_singleton,left_size] at c
    refine ⟨(small (Or.inr rfl)).mpr ⟨?_,⟨?_,v.left,v.right⟩⟩,by omega⟩
    · rw [l,r]
      rintro x hx (q|j|d) hy <;> simp [B] at hy
      obtain rfl := mem_singleton.mp hx
      exact fun e => e
    · intro z t e
      refine ⟨v.edge e,fun a => free_l.mp a (row e),fun a => free_r.mp a (col e),?_⟩
      intro _ x hx y hy g u
      rw [l,mem_singleton] at hx
      rw [r] at hy
      subst x
      rcases t with q|b
      · have s : Sum.inl q ∈ cols M := by rw [m.2.2]; simp [Q]
        obtain ⟨i,f⟩ := mem_cols.mp s
        have eq := v.right (sub f) e
        subst z
        have hi := row f
        rw [m.2.1] at hi
        rcases i with x|i|z <;> simp [dat] at hi
        rcases y with q|j|d <;> simp [B] at hy
        exact u (hij i hi j hy)
      · exact g
  exact ⟨_,done' w.1 free right sub⟩

theorem result (A : Board h) (hp : 1 ≤ p) :
    (beta (graph A p) 2 = 2*h ↔ Square A p) ∧
    (chiB (graph A p) = chi (graph A p) + 1 ↔ Square A p) ∧
    (chiB (graph A p) = chi (graph A p) ↔ ¬Square A p) ∧
    chiB (graph A p) ≤ chi (graph A p) + 1 := by
  obtain ⟨M,v,c⟩ := minimum (graph A p) 2
  have l := beta_le_nu (graph A p) 2
  rw [maximum_size A hp] at l
  rw [b_chromatic,chromatic,total,maximum_size A hp,left_size,right_size]
  by_cases a : Square A p
  · obtain ⟨N,w,n⟩ := forward a
    have := w.le
    have := (reverse v hp (by omega)).1
    simp [a]; omega
  · have b : ¬ M.card < 2*h+1 := fun lt => a (reverse v hp lt).2
    simp [a]; omega

end Equality

def exceptEdges (M N : Edges L R) := M \ N
namespace Isolate
section
omit [Fintype L] [Fintype R]
def graph (G : Graph L R) (d : ℕ) : Graph (L ⊕ Fin d) R
  | .inl i,j => G i j
  | .inr _,_ => False
def extend (M : Edges L R) (d : ℕ) : Edges (L ⊕ Fin d) R :=
  M.image (fun e => (Sum.inl e.1,e.2))

@[simp] theorem old {i : L} {y : R} : (Sum.inl i,y) ∈ extend M d ↔ (i,y) ∈ M := by
  simp [extend,mem_image]
@[simp] theorem new {i : Fin d} {y : R} : (Sum.inr i,y) ∉ extend M d := by
  simp [extend]
theorem size (M : Edges L R) (d : ℕ) : (extend M d).card = M.card := by
  apply card_image_of_injective
  rintro ⟨i,j⟩ ⟨a,b⟩ h
  simpa using h

theorem valid : Valid (graph G d) (extend M d) ↔ Valid G M := by
  constructor
  · intro v
    exact ⟨fun _ _ e => v.edge (old.mpr e),
      fun _ _ _ a b => v.left (old.mpr a) (old.mpr b),
      fun _ _ _ a b => Sum.inl.inj (v.right (old.mpr a) (old.mpr b))⟩
  · intro v
    constructor
    · rintro (i|i) j e
      · exact v.edge (old.mp e)
      · exact (new e).elim
    · rintro (i|i) j k e f
      · exact v.left (old.mp e) (old.mp f)
      · exact (new e).elim
    · rintro j (i|i) (a|a) e f
      · exact congrArg _ (v.right (old.mp e) (old.mp f))
      · exact (new f).elim
      · exact (new e).elim
      · exact (new e).elim

end

theorem back {H : Edges (L ⊕ Fin d) R} (u : Valid (graph G d) H) :
    ∃ M, H = extend M d := by
  refine ⟨pairs (fun i j => (Sum.inl i,j) ∈ H),?_⟩
  ext ⟨i|i,j⟩
  · simp
  · exact iff_of_false (fun h => u.edge h) new

omit [Fintype L] [Fintype R] in
theorem diff (M N : Edges L R) (d : ℕ) :
    exceptEdges (extend M d) (extend N d) = extend (exceptEdges M N) d := by
  ext ⟨i|i,j⟩ <;> simp [exceptEdges]

theorem preserve : Local (graph G d) (extend M d) k ↔ Local G M k := by
  rw [← replacement_iff,← replacement_iff]
  constructor
  · rintro ⟨v,h⟩
    refine ⟨valid.mp v,?_⟩
    rintro ⟨N,u,c,l⟩
    exact h ⟨_,valid.mpr u,by rw [size,size,c],by change (exceptEdges (extend N d) (extend M d)).card ≤ k; rw [diff,size]; exact l⟩
  · rintro ⟨v,h⟩
    refine ⟨valid.mpr v,?_⟩
    rintro ⟨H,u,c,l⟩
    obtain ⟨N,rfl⟩ := back u
    rw [size,size] at c
    change (exceptEdges (extend N d) (extend M d)).card ≤ k at l
    rw [diff,size] at l
    exact h ⟨_,valid.mp u,c,l⟩

theorem unchanged (G : Graph L R) (d k : ℕ) :
    nu (graph G d) = nu G ∧ beta (graph G d) k = beta G k := by
  constructor
  · obtain ⟨H,v,c⟩ := maximum (graph G d)
    obtain ⟨N,rfl⟩ := back v
    obtain ⟨M,u,b⟩ := maximum G
    have := (valid.mp v).le
    have l := ((valid (d := d)).mpr u).le
    rw [size] at l c
    omega
  · obtain ⟨H,v,c⟩ := minimum (graph G d) k
    obtain ⟨N,rfl⟩ := back v.1
    obtain ⟨M,u,b⟩ := minimum G k
    have := (preserve.mp v).le
    have l := (preserve (d := d) |>.mpr u).le
    rw [size] at l c
    omega

theorem balance {h p : ℕ} (A : Board h) (hp : 1 ≤ p) :
    let G := Equality.graph A p
    Fintype.card (Equality.Left h ⊕ Fin (p-1)) = Fintype.card (Equality.Right h p) ∧
      nu (graph G (p-1)) = nu G ∧ beta (graph G (p-1)) 2 = beta G 2 := by
  intro H
  exact ⟨by rw [Fintype.card_sum,Equality.left_size,Fintype.card_fin,Equality.right_size]; omega,
    unchanged H _ _⟩
end Isolate

theorem color_transfer {h : ℕ} (A : Board h) (p : ℕ) :
    let G := Varying.enlarged A 2
    delta G = 0 ∧ (p ≤ chiB G - chi G ↔ Square A p) := by
  intro H
  have e := (Varying.varying_gap A (k := 2) (by omega)).1.size
  refine ⟨?_,?_⟩
  · change nu H = _ ∧ _ at e
    rw [delta,total,e.1,← e.2]; omega
  · rw [gap]
    exact Varying.preserved A (by omega) p
end Matching
