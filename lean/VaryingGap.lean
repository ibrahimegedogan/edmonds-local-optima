module
public import ShortestAug

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
variable {L R : Type} [Fintype L] [Fintype R]
variable {G : Graph L R} {M N : Edges L R} {j k d : ℕ}

/-- The input target is the order of an all-one square, including the empty square. -/
def Square (A : Graph L R) (p : ℕ) :=
  ∃ X : Finset L, ∃ Y : Finset R, X.card = p ∧ Y.card = p ∧ ∀ i ∈ X, ∀ j ∈ Y, A i j

omit [Fintype L] [Fintype R] in
theorem Square.down {p q : ℕ} (s : Square G p) (l : q ≤ p) : Square G q := by
  obtain ⟨X,Y,rfl,c,h⟩ := s
  obtain ⟨A,a,b⟩ := exists_subset_card_eq l
  obtain ⟨B,u,v⟩ := exists_subset_card_eq (show q ≤ Y.card by omega)
  exact ⟨A,B,b,v,fun i hi j hj => h i (a hi) j (u hj)⟩

omit [Fintype L] [Fintype R] in
theorem square_zero (G : Graph L R) : Square G 0 := ⟨∅,∅,rfl,rfl,by simp⟩

variable {h p : ℕ}
abbrev Board (h : ℕ) := Graph (Fin h) (Fin h)
def maxBicliqueOrder (A : Board h) := Nat.findGreatest (Square A) h
theorem square_iff (A : Board h) (p : ℕ) : Square A p ↔ p ≤ maxBicliqueOrder A := by
  constructor
  · intro s
    have b : p ≤ h := by
      obtain ⟨X,Y,rfl,_,_⟩ := s
      simpa using card_le_univ X
    exact Nat.le_findGreatest b s
  · exact fun l => (show Square A (maxBicliqueOrder A) from
      Nat.findGreatest_spec (Nat.zero_le _) (square_zero A)).down l

section SumHelpers
variable {A B : Type} [Fintype A] [Fintype B]
def embedL (B : Type) (X : Finset A) : Finset (A ⊕ B) := X.image Sum.inl
def embedR (A : Type) (Y : Finset B) : Finset (A ⊕ B) := Y.image Sum.inr
def lefts (X : Finset (A ⊕ B)) := univ.filter fun i => Sum.inl i ∈ X
def rights (X : Finset (A ⊕ B)) := univ.filter fun j => Sum.inr j ∈ X

omit [Fintype A] [Fintype B] in
@[simp] theorem el_size (B : Type) (X : Finset A) : (embedL B X).card = X.card :=
  card_image_of_injective _ Sum.inl_injective
omit [Fintype A] [Fintype B] in
@[simp] theorem er_size (A : Type) (Y : Finset B) : (embedR A Y).card = Y.card :=
  card_image_of_injective _ Sum.inr_injective

variable {X : Finset (A ⊕ B)} {i : A} {b : B}
omit [Fintype B] in
@[simp] theorem in_lefts : i ∈ lefts X ↔ Sum.inl i ∈ X := by simp [lefts]
omit [Fintype A] in
@[simp] theorem in_rights : b ∈ rights X ↔ Sum.inr b ∈ X := by simp [rights]
omit [Fintype A] [Fintype B] in
@[simp] theorem el_mem {S : Finset A} : Sum.inl i ∈ embedL B S ↔ i ∈ S := by simp [embedL]
omit [Fintype A] [Fintype B] in
@[simp] theorem er_mem {S : Finset B} : Sum.inr b ∈ embedR A S ↔ b ∈ S := by simp [embedR]
omit [Fintype A] [Fintype B] in
@[simp] theorem el_no {S : Finset A} : Sum.inr b ∉ embedL B S := by simp [embedL]
omit [Fintype A] [Fintype B] in
@[simp] theorem er_no {S : Finset B} : Sum.inl i ∉ embedR A S := by simp [embedR]

theorem split_card (X : Finset (A ⊕ B)) : X.card = (lefts X).card + (rights X).card := by
  have eq : X = (lefts X).disjSum (rights X) := by ext (a|b) <;> simp
  exact eq ▸ by simp [lefts,rights]

theorem restrict_left (h : ∀ b, Sum.inr b ∉ X) : (lefts X).card = X.card := by
  have e : rights X = ∅ := by ext; simp [h]
  have t := split_card X
  rw [e,card_empty,add_zero] at t
  exact t.symm
end SumHelpers

omit [Fintype L] [Fintype R] in
theorem Block.merge {X Z : Finset L} {Y W : Finset R}
    (b : Block G M X Y) (c : Block G N Z W) (l : Disjoint X Z) (r : Disjoint Y W) :
    Block G (M ∪ N) (X ∪ Z) (Y ∪ W) := by
  obtain ⟨v,rfl,rfl⟩ := b
  obtain ⟨u,rfl,rfl⟩ := c
  exact ⟨v.join u (fun _ h => disjoint_left.mp l h) (fun _ h => disjoint_left.mp r h),
    image_union _ _,image_union _ _⟩

theorem full_block [DecidableEq L] [DecidableEq R] {X : Finset L} {Y : Finset R} {P : Finset L} {Q : Finset R}
    (eq : X.card = Y.card) (le : (X \ P).card ≤ (Y ∩ Q).card)
    (u : ∀ x ∈ X, ∀ y ∈ Y, x ∈ P ∨ y ∈ Q → G x y) :
    ∃ M, Block G M X Y := by
  apply hall eq
  intro S sub
  rcases S.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  by_cases c : ∃ i ∈ S, i ∈ P
  · obtain ⟨i,a,b⟩ := c
    have l : Y ⊆ neighbors G S ∩ Y :=
      fun j hj => mem_inter.mpr ⟨nb.mpr ⟨i,a,u i (sub a) j hj (.inl b)⟩,hj⟩
    exact (card_le_card sub).trans (eq.trans_le (card_le_card l))
  have s : S ⊆ X \ P := fun i hi => mem_sdiff.mpr ⟨sub hi,fun p => c ⟨i,hi,p⟩⟩
  have q : Y ∩ Q ⊆ neighbors G S ∩ Y := by
    intro j hj
    obtain ⟨l,r⟩ := mem_inter.mp hj
    exact mem_inter.mpr ⟨nb.mpr ⟨x,hx,u x (sub hx) j l (.inr r)⟩,l⟩
  exact (card_le_card s).trans (le.trans (card_le_card q))

namespace Varying
def graph (A : Board h) : Graph (Fin h ⊕ Fin h) (Fin h ⊕ Fin h)
  | .inl i,.inl j => ¬ A i j
  | _,_ => True

theorem witness {A : Board h} (s : Square A p) :
    ∃ M, Local (graph A) M 1 ∧ M.card + p = 2*h := by
  obtain ⟨I,J,ci,cj,hij⟩ := s
  let X := embedL (Fin h) I
  let Y := embedL (Fin h) J
  let P := embedR (Fin h) (univ : Finset (Fin h))
  have aX : X.card = p := by simp [X,ci]
  have aY : Y.card = p := by simp [Y,cj]
  have eq : (univ \ X).card = (univ \ Y).card := by simp [card_sdiff,aX,aY]
  have l : (univ \ X) \ P ⊆ embedL (Fin h) (univ : Finset (Fin h)) := by
    rintro (i|i) hi
    · simp
    · simp [P] at hi
  have r : P ⊆ (univ \ Y) ∩ P := by
    rintro (i|i) hi <;> simp [P,Y] at hi ⊢
  have le : ((univ \ X) \ P).card ≤ ((univ \ Y) ∩ P).card := by
    apply (card_le_card l).trans
    apply le_trans _ (card_le_card r)
    simp [P]
  obtain ⟨M,v,b,c⟩ := full_block (P := P) (Q := P) (G := graph A) eq le (by
    rintro (i|i) _ (j|j) _ e <;> simp [P,graph] at e ⊢)
  have fx : freeL M = X := by rw [freeL,b]; ext; simp
  have fy : freeR M = Y := by rw [freeR,c]; ext; simp
  refine ⟨M,?_,?_⟩
  · apply local_intro v
    intro n x y lt t e
    have : n = 0 := by omega
    subst n
    have u := free_l.mpr (reach_zero.mp t)
    rw [fx] at u
    by_contra f
    have w := free_r.mpr f
    rw [fy] at w
    cases x with
    | inr i => exact el_no u
    | inl i =>
      cases y with
      | inr j => exact el_no w
      | inl j => exact e (hij i (el_mem.mp u) j (el_mem.mp w))
  · have := v.fr
    rw [fx,aX,Fintype.card_sum,Fintype.card_fin] at this
    omega

theorem perfect (A : Board h) : HasPerfect (graph A) := by
  obtain ⟨M,v,c⟩ := witness (square_zero A)
  exact ⟨M,v.1,v.1.full (by simp; omega) (by simp; omega)⟩

theorem extract {A : Board h} {M} (v : Local (graph A) M 1) :
    Square A (2*h-M.card) := by
  have l := v.1.fr
  have r := v.1.fc
  simp only [Fintype.card_sum,Fintype.card_fin] at l r
  by_cases z : 2*h-M.card = 0
  · rw [z]; exact square_zero A
  have clear := ((small (Or.inl rfl)).mp v).1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (freeL M).card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (freeR M).card by omega)
  have a : ∀ i, Sum.inr i ∉ freeL M := fun i hi => clear _ hi _ hy (by cases y <;> trivial)
  have b : ∀ j, Sum.inr j ∉ freeR M := fun j hj => clear _ hx _ hj (by cases x <;> trivial)
  refine ⟨lefts (freeL M),lefts (freeR M),by rw [restrict_left a]; omega,
    by rw [restrict_left b]; omega,?_⟩
  intro i hi j hj
  exact not_not.mp (clear _ (in_lefts.mp hi) _ (in_lefts.mp hj))

theorem identity (A : Board h) :
    2*h - beta (graph A) 1 = maxBicliqueOrder A := by
  obtain ⟨M,v,c⟩ := minimum (graph A) 1
  have t := (square_iff A _).mp (extract v)
  obtain ⟨N,u,b⟩ := witness ((square_iff A _).mpr (le_refl (maxBicliqueOrder A)))
  have := u.le
  omega

def enlarged (A : Board h) (k : ℕ) := PrivatePath.graph (graph A) (k-1)
theorem varying_gap (A : Board h) (hk : 1 ≤ k) :
    HasPerfect (enlarged A k) ∧
    Fintype.card (PrivatePath.Row (Fin h ⊕ Fin h) (k-1)) - beta (enlarged A k) k =
      maxBicliqueOrder A := by
  refine ⟨PrivatePath.perfect (perfect A) _,?_⟩
  have g := PrivatePath.gap (graph A) 1 (k-1)
  rw [show 1+(k-1)=k by omega,Fintype.card_sum,Fintype.card_fin,← Nat.two_mul,identity] at g
  exact g

theorem preserved (A : Board h) (hk : 1 ≤ k) (p : ℕ) :
    p ≤ nu (enlarged A k) - beta (enlarged A k) k ↔ Square A p := by
  obtain ⟨u,e⟩ := varying_gap A hk
  rw [u.size.1,e,square_iff]
end Varying
end Matching
