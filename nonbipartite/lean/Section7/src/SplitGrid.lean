module
public import Contraction
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card

@[expose] public section
noncomputable section
open Classical Finset
namespace Blossom.Grid

/-- Zero-based indices. The four base vertices are x, a, z, y, in that order.
    False arms are left, true arms right. A true cell is an output. -/
inductive Site (m k : ℕ)
  | base (i : Fin 4)
  | arm (s : Bool) (i : Fin m) (h : Fin (2*k))
  | cell (out : Bool) (r : Fin (2*m)) (c : Fin m)
  deriving Fintype

open Site
variable {m k : ℕ} {V : Type} {G : SimpleGraph V}

def tip (p : 0 < k) (s : Bool) (i : Fin m) : Site m k :=
  arm s i ⟨2*k-1,by omega⟩

def K (m k : ℕ) : Set (Site m k) := {v | ∃ o r c, v = cell o r c}

def pins (p : 0 < k) (s : Bool) (A : Finset (Fin m)) := A.image (tip p s)

def target (p : 0 < k) (A B : Finset (Fin m)) :=
  K m k ∪ (↑(pins p false A) : Set (Site m k)) ∪ ↑(pins p true B)

def out : Site m k → Prop
  | cell o _ _ => o = true
  | arm s _ _ => s = false
  | base _ => False

def wire (_p : 0 < k) : Site m k → Site m k → Prop
  | cell true r c, cell false t d =>
    (r = t ∧ c = d) ∨ (r = t ∧ c.val+1 = d.val) ∨ (r.val+1 = t.val ∧ c = d)
  | arm false i h, cell false r c => h.val = 2*k-1 ∧ r.val = i.val ∧ c.val = 0
  | cell true r c, arm true i h => h.val = 2*k-1 ∧ r.val = m+i.val ∧ c.val+1 = m
  | _, _ => False

theorem polar {p : 0 < k} {a b : Site m k} (h : wire p a b) : out a ∧ ¬ out b := by
  cases a <;> cases b <;> simp only [wire,out] at * <;> split at h <;> simp_all

def network (m : ℕ) (p : 0 < k) : SimpleGraph (Site m k) where
  Adj a b := wire p a b ∨ wire p b a
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨fun _ e => by
    have h := polar (e.elim id id)
    exact h.2 h.1⟩

theorem targetCell {p : 0 < k} {A B : Finset (Fin m)} {o r c} :
    cell o r c ∈ target p A B := Or.inl (Or.inl ⟨_,_,_,rfl⟩)

theorem targetArm {p : 0 < k} {A B : Finset (Fin m)} {s i h} :
    arm s i h ∈ target p A B ↔ h.val = 2*k-1 ∧ i ∈ (if s then B else A) := by
  cases s <;> simp [target,K,pins,tip,Fin.ext_iff] <;> grind

theorem pinCard (p : 0 < k) (s : Bool) (A : Finset (Fin m)) :
    (pins p s A).card = A.card :=
  card_image_of_injective _ (by intro i j h; simpa [tip] using h)

theorem pinDisjoint (p : 0 < k) (A B : Finset (Fin m)) :
    Disjoint (pins p false A) (pins p true B) := by
  apply disjoint_left.mpr
  intro i h t
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  obtain ⟨b,_,e⟩ := mem_image.mp t
  cases e

/-- A directed matching between its two shores, expressed by local incidences. -/
theorem orient {S : Set V} (f : V → Prop) (E : Reln V)
    (edges : ∀ ⦃a b⦄, E a b → G.Adj a b ∧ f a ∧ ¬ f b ∧ a ∈ S ∧ b ∈ S)
    (left : ∀ a ∈ S, f a → ∃! b, E a b)
    (right : ∀ b ∈ S, ¬ f b → ∃! a, E a b) :
    ∃ M, PM G S M := by
  refine ⟨fun a b => E a b ∨ E b a,⟨?_,fun _ _ e => e.symm,?_⟩,?_⟩
  · rintro i j (e|e)
    · exact (edges e).1
    exact (edges e).1.symm
  · rintro i j z (e|e) (q|q)
    · exact (left i (edges e).2.2.2.1 (edges e).2.1).unique e q
    · exact ((edges q).2.2.1 (edges e).2.1).elim
    · exact ((edges e).2.2.1 (edges q).2.1).elim
    exact (right i (edges e).2.2.2.2 (edges e).2.2.1).unique e q
  intro a
  constructor
  · rintro ⟨_,h|h⟩
    · exact (edges h).2.2.2.1
    exact (edges h).2.2.2.2
  intro h
  by_cases l : f a
  · obtain ⟨b,e,_⟩ := left a h l
    exact ⟨b,Or.inl e⟩
  obtain ⟨b,e,_⟩ := right a h l
  exact ⟨b,Or.inr e⟩

theorem shoreCount [Fintype V] {S : Set V} {M : Reln V} (h : PM G S M) (f : V → Prop)
    (e : ∀ ⦃a b⦄, G.Adj a b → (f a ↔ ¬ f b)) :
    (S ∩ {v | f v}).toFinset.card = (S ∩ {v | ¬ f v}).toFinset.card := by
  let g (i) := if t : i ∈ supp M then Classical.choose t else i
  have q {i} (s : i ∈ S) : M i (g i) := by
    have l := (h.covers i).mpr s
    simp only [g,dite_eq_left l]
    exact Classical.choose_spec l
  apply card_bij' (fun i _ => g i) (fun i _ => g i)
  · intro i hi
    obtain ⟨s,l⟩ := Set.mem_toFinset.mp hi
    exact Set.mem_toFinset.mpr ⟨(h.ends (q s)).2,(e (h.edge (q s))).mp l⟩
  · intro i hi
    obtain ⟨s,l⟩ := Set.mem_toFinset.mp hi
    exact Set.mem_toFinset.mpr ⟨(h.ends (q s)).2,(e (h.edge (h.sym (q s)))).mpr l⟩
  all_goals
    intro i hi
    have t := q (Set.mem_toFinset.mp hi).1
    exact h.uniq (q (h.ends t).2) (h.sym t)

theorem necessary {p : 0 < k} {A B : Finset (Fin m)} {M}
    (h : PM (network m p) (target p A B) M) : A.card = B.card := by
  let half (o : Bool) := (univ : Finset (Fin (2*m) × Fin m)).image
    (fun t => (cell o t.1 t.2 : Site m k))
  have sz (o) : (half o).card = Fintype.card (Fin (2*m) × Fin m) := by
    unfold half
    rw [card_image_of_injective _ (by rintro ⟨a,b⟩ ⟨c,d⟩ e; simpa using e),card_univ]
  have d (s o : Bool) (U : Finset (Fin m)) : Disjoint (half o) (pins p s U) := by
    apply disjoint_left.mpr
    rintro i l r
    obtain ⟨_,_,rfl⟩ := mem_image.mp l
    obtain ⟨_,_,e⟩ := mem_image.mp r
    cases e
  have eq := shoreCount h out (by
    rintro a b (e|e) <;> have t := polar e <;> tauto)
  have a : (target p A B ∩ {v | out v}).toFinset = half true ∪ pins p false A := by
    ext v
    rw [Set.mem_toFinset,Set.mem_inter_iff,Set.mem_ofPred_eq]
    cases v with
    | base => simp [half,target,pins,K,tip]
    | arm s i h => cases s <;> simp [half,targetArm,pins,out,tip,Fin.ext_iff]; grind
    | cell o i j => cases o <;> simp [half,targetCell,pins,out,tip]
  have b : (target p A B ∩ {v | ¬ out v}).toFinset = half false ∪ pins p true B := by
    ext v
    rw [Set.mem_toFinset,Set.mem_inter_iff,Set.mem_ofPred_eq]
    cases v with
    | base => simp [half,target,pins,K,tip]
    | arm s i h => cases s <;> simp [half,targetArm,pins,out,tip,Fin.ext_iff]; grind
    | cell o i j => cases o <;> simp [half,targetCell,pins,out,tip]
  rw [a,b,card_union_of_disjoint (d _ _ _),card_union_of_disjoint (d _ _ _),sz,sz,
    pinCard,pinCard] at eq
  omega

end Blossom.Grid
