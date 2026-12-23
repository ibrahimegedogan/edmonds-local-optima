module
public import GridRoutes
public import RepairCost

@[expose] public section
noncomputable section
open Classical Finset
namespace Blossom.Grid

open Site
variable {m k : ℕ} {p : 0 < k} {a b : Site m k}

/-- The path, arms, and disjoint joins between the first vertices of
    consecutive arms on each side. -/
inductive Frame : Site m k → Site m k → Prop
  | path {i j : Fin 4} : i.val+1 = j.val → Frame (base i) (base j)
  | start {s i h} : h.val = 0 → Frame (base 3) (arm s i h)
  | step {s i h g} : h.val+1 = g.val → Frame (arm s i h) (arm s i g)
  | pair {s i j h} : h.val = 0 → i.val % 2 = 0 → i.val+1 = j.val →
      Frame (arm s i h) (arm s j h)

theorem frameNe (h : Frame a b) : a ≠ b := by
  cases h <;> simp [Fin.ext_iff] <;> omega

def ambient (m : ℕ) (p : 0 < k) : SimpleGraph (Site m k) where
  Adj a b := (network m p).Adj a b ∨ Frame a b ∨ Frame b a
  symm := ⟨fun _ _ e => e.elim (fun g => Or.inl g.symm) (fun t => Or.inr t.symm)⟩
  loopless := ⟨fun _ e => e.elim (fun g => g.ne rfl)
    (fun t => frameNe (t.elim id id) rfl)⟩

theorem frameEdge (h : Frame a b) : (ambient m p).Adj a b := Or.inr (Or.inl h)

theorem mono (p : 0 < k) (m) : network m p ≤ ambient m p := fun _ _ e => Or.inl e

theorem pmMap {V : Type} {G H : SimpleGraph V} {S : Set V} {M : Reln V}
    (q : PM G S M) (h : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → H.Adj i j) : PM H S M :=
  ⟨⟨fun _ _ e => h _ (q.ends e).1 _ (q.ends e).2 (q.edge e),q.sym,q.uniq⟩,q.covers⟩

theorem noFrame {A B : Finset (Fin m)} (u : a ∈ target p A B) (v : b ∈ target p A B) :
    ¬ Frame a b := by
  intro e
  cases e with
  | path | start => simp [target,pins,K,tip] at u
  | step =>
    have := (targetArm.mp u).1
    have := (targetArm.mp v).1
    omega
  | pair =>
    have := (targetArm.mp u).1
    omega

theorem embeddedSignature (p : 0 < k) (A B : Finset (Fin m)) :
    (∃ M, PM (ambient m p) (target p A B) M) ↔ A.card = B.card := by
  rw [← signature p A B]
  constructor
  · rintro ⟨_,h⟩
    exact ⟨_,pmMap h (fun _ l _ r e => e.resolve_right
      (fun t => t.elim (noFrame l r) (noFrame r l)))⟩
  exact fun ⟨_,h⟩ => ⟨_,pmMap h (fun _ _ _ _ e => mono p m e)⟩

def arms (m k : ℕ) : Set (Site m k) := {v | ∃ s i h, v = arm s i h}

theorem armsPM (m : ℕ) (p : 0 < k) : ∃ M, PM (ambient m p) (arms m k) M := by
  let even : Site m k → Prop
    | arm _ _ h => h.val % 2 = 0
    | _ => False
  let E : Reln (Site m k) := fun a b =>
    ∃ s i h g, a = arm s i h ∧ b = arm s i g ∧ h.val % 2 = 0 ∧ h.val+1 = g.val
  apply orient even E
  · rintro _ _ ⟨s,i,h,g,rfl,rfl,l,e⟩
    exact ⟨frameEdge (.step e),l,show g.val % 2 ≠ 0 by omega,⟨_,_,_,rfl⟩,_,_,_,rfl⟩
  · rintro _ ⟨s,i,h,rfl⟩ e
    change h.val % 2 = 0 at e
    let g : Fin (2*k) := ⟨h.val+1,by omega⟩
    refine ⟨arm s i g,⟨_,_,_,_,rfl,rfl,e,rfl⟩,?_⟩
    rintro _ ⟨t,j,u,v,q,rfl,_,d⟩
    cases q
    congr 1; exact Fin.ext d.symm
  rintro _ ⟨s,i,h,rfl⟩ e
  change h.val % 2 ≠ 0 at e
  let g : Fin (2*k) := ⟨h.val-1,by omega⟩
  refine ⟨arm s i g,⟨_,_,_,_,rfl,rfl,by dsimp [g]; omega,by dsimp [g]; omega⟩,?_⟩
  rintro _ ⟨t,j,u,v,rfl,q,_,d⟩
  cases q
  congr 1; apply Fin.ext; dsimp [g]; omega

theorem tailPM (m : ℕ) (p : 0 < k) : ∃ M, PM (ambient m p) (arms m k ∪ K m k) M := by
  obtain ⟨N,n⟩ := (embeddedSignature p (∅ : Finset (Fin m)) ∅).mpr rfl
  simp only [target,pins,image_empty,coe_empty,Set.union_empty] at n
  obtain ⟨M,t⟩ := armsPM m p
  exact ⟨_,t.combine n (by
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,_,_,rfl⟩ ⟨_,_,_,q⟩
    cases q)⟩

theorem nearBase (m : ℕ) (p : 0 < k) :
    ∃ M, Near (ambient m p) M (base 0) (base 3) ∧ M (base 1) (base 2) := by
  obtain ⟨M,h⟩ := tailPM m p
  let E : Reln (Site m k) := fun a b =>
    (a = base 1 ∧ b = base 2) ∨ (a = base 2 ∧ b = base 1)
  have f : (ambient m p).Adj (base 1) (base 2) := frameEdge (.path rfl)
  have e : PM (ambient m p) {base 1,base 2} E := by
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact f
      exact f.symm
    · intro i j t; unfold E at *; tauto
    · intro i j z l r; unfold E at *; grind
    intro v
    simp [supp,E,exists_or]
  have q := e.combine h (by simp [Set.disjoint_insert_left,arms,K])
  have eq : ({base 1,base 2} : Set (Site m k)) ∪ (arms m k ∪ K m k) =
      except (base 0) (base 3) := by
    ext v
    cases v with
    | base i => simp [arms,K,except]; omega
    | arm | cell => simp [arms,K,except]
  rw [eq] at q
  exact ⟨_,⟨by simp,q⟩,Or.inl (Or.inl ⟨rfl,rfl⟩)⟩

theorem ambientPM (m : ℕ) (p : 0 < k) : ∃ M, PM (ambient m p) Set.univ M := by
  obtain ⟨_,h,e⟩ := nearBase m p
  have r := h.move (frameEdge (.path rfl)) e
  obtain ⟨P,u,_⟩ := closePair r (frameEdge (.path rfl))
  exact ⟨P,u⟩

theorem baseAdj {i : Fin 4} (e : (ambient m p).Adj (base i) a) (t : i ≠ 3) :
    ∃ j : Fin 4, a = base j ∧ (i.val+1 = j.val ∨ j.val+1 = i.val) := by
  rcases e with (e|e)|e|e
  · cases a <;> simp [wire] at e
  · cases a <;> simp [wire] at e
  · cases e with
    | path l => exact ⟨_,rfl,Or.inl l⟩
    | start => contradiction
  cases e with
  | path l => exact ⟨_,rfl,Or.inr l⟩

theorem Dbase : a ∈ D (ambient m p) (base 3) ↔ a = base 0 ∨ a = base 2 := by
  constructor
  · rintro ⟨M,h⟩
    by_contra! t
    have forced (i : Fin 4) (l : i = 0 ∨ i = 2) : M (base i) (base 1) := by
      obtain ⟨v,e⟩ := (h.pm.covers (base i)).mpr ⟨by grind,by simp; omega⟩
      obtain ⟨j,rfl,u⟩ := baseAdj (h.pm.edge e) (by omega)
      have z := (h.pm.ends e).2.2
      simp only [Site.base.injEq,ne_eq] at z
      have : j = 1 := by omega
      exact this ▸ e
    have bad := h.pm.uniq (h.pm.sym (forced 0 (Or.inl rfl))) (h.pm.sym (forced 2 (Or.inr rfl)))
    simp at bad
  obtain ⟨_,h,e⟩ := nearBase m p
  rintro (rfl|rfl)
  · exact h.exposed
  exact (h.move (frameEdge (.path rfl)) e).exposed

theorem Abase : a ∈ A (ambient m p) (base 3) ↔ a = base 1 := by
  constructor
  · rintro ⟨l,_,d,h,e⟩
    rcases Dbase.mp h with rfl|rfl <;>
      obtain ⟨j,rfl,u⟩ := baseAdj e (by decide) <;>
      simp only [ne_eq,Site.base.injEq] at l ⊢ <;> omega
  rintro rfl
  exact ⟨by simp,by rw [Dbase]; simp,base 0,Dbase.mpr (Or.inl rfl),frameEdge (.path rfl)⟩

theorem Cbase (m : ℕ) (p : 0 < k) :
    C (ambient m p) (base 3) = arms m k ∪ K m k := by
  ext v
  simp only [C,core,Set.mem_compl_iff,Set.mem_union,Set.mem_singleton_iff,Dbase,Abase]
  cases v with
  | base i => simp [arms,K]; omega
  | arm | cell => simp [arms,K]

end Blossom.Grid
