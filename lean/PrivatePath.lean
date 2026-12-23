module
public import Defs

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
variable {L R : Type} [Fintype L] [Fintype R]
variable {G : Graph L R} {M N : Edges L R} {j k d : ℕ}

def pairs (p : Graph L R) : Edges L R := univ.filter (fun e => p e.1 e.2)
@[simp] theorem mem_pairs {p : Graph L R} {x : L} {y : R} :
    (x,y) ∈ pairs p ↔ p x y := by simp [pairs]

omit [Fintype L] [Fintype R] in
theorem local_intro (v : Valid G M)
    (h : ∀ ⦃n x y⦄, n < k → Reach G M n x → G x y → y ∈ cols M) : Local G M k := by
  refine ⟨v,?_⟩
  cases k with
  | zero => exact no_zero G M
  | succ k =>
    intro p
    obtain ⟨x,y,r,e,f⟩ := (short_iff v).mp p
    exact f (h (Nat.lt_succ_self k) r e)

theorem Valid.full (v : Valid G M) (hl : M.card = Fintype.card L)
    (hr : M.card = Fintype.card R) : Perfect M :=
  ⟨eq_univ_of_card _ (v.nr.trans hl),eq_univ_of_card _ (v.nc.trans hr)⟩

theorem Valid.sizes (v : Valid G M) (p : Perfect M) :
    M.card = Fintype.card L ∧ M.card = Fintype.card R :=
  ⟨by rw [← v.nr,p.1,card_univ],by rw [← v.nc,p.2,card_univ]⟩

namespace PrivatePath
abbrev Row (L : Type) (d : ℕ) := L × Fin (d+1)
abbrev Col (L R : Type) (d : ℕ) := R ⊕ (L × Fin d)
def graph (G : Graph L R) (d : ℕ) : Graph (Row L d) (Col L R d)
  | (x,i), .inl y => i = 0 ∧ G x y
  | (x,i), .inr (z,b) => x = z ∧ (i.val = b.val ∨ i.val = b.val+1)

variable {H : Edges (Row L d) (Col L R d)}
def project (H : Edges (Row L d) (Col L R d)) : Edges L R :=
  pairs fun x y => ((x,0),.inl y) ∈ H

@[simp] theorem proj {x : L} {y : R} :
    (x,y) ∈ project H ↔ ((x,0),.inl y) ∈ H := mem_pairs

theorem project_valid (v : Valid (graph G d) H) : Valid G (project H) := by
  constructor
  · exact fun _ _ h => (v.edge (proj.mp h)).2
  · exact fun _ _ _ a b => Sum.inl.inj (v.left (proj.mp a) (proj.mp b))
  · exact fun _ _ _ a b => (Prod.mk.inj (v.right (proj.mp a) (proj.mp b))).1

theorem orig (v : Valid (graph G d) H) (y : R) :
    Sum.inl y ∈ cols H ↔ y ∈ cols (project H) := by
  constructor
  · intro h
    obtain ⟨⟨x,i⟩,a⟩ := mem_cols.mp h
    have hi : i = 0 := (v.edge a).1
    subst i
    exact col (proj.mpr a)
  · intro h
    obtain ⟨x,a⟩ := mem_cols.mp h
    exact col (proj.mp a)

/- If the incoming edge is unavailable, search outwards until a free row
appears, then reverse along the forced matched edges. -/
omit [Fintype L] [Fintype R] in
theorem outward (v : Valid (graph G d) H) (x : L) (i : Fin (d+1))
    (ho : ∀ y : R, ((x,i),.inl y) ∉ H)
    (hp : ∀ b : Fin d, i.val = b.val+1 → ((x,i),.inr (x,b)) ∉ H) :
    Reach (graph G d) H (d-i.val) (x,i) := by
  by_cases h : (x,i) ∈ rows H
  · obtain ⟨y,a⟩ := mem_rows.mp h
    cases y with
    | inl y => exact (ho y a).elim
    | inr p =>
      obtain ⟨z,b⟩ := p
      have e : x = z ∧ (i.val = b.val ∨ i.val = b.val+1) := v.edge a
      obtain ⟨rfl,e⟩ := e
      have eq := e.resolve_right (fun r => hp b r a)
      let t : Fin (d+1) := ⟨b.val+1,by omega⟩
      have tv : t.val = b.val+1 := rfl
      have r := outward v x t (by
        intro y g
        have : t = 0 := (v.edge g).1
        rw [this,Fin.val_zero] at tv
        omega) (by
          intro c h' g
          have bc : b = c := Fin.ext (by omega)
          subst c
          have it : i = t := (Prod.mk.inj (v.right a g)).2
          omega)
      rw [show d-i.val = (d-t.val)+1 by omega]
      exact .step r (show graph G d (x,t) (.inr (x,b)) from ⟨rfl,Or.inr tv⟩) a
  · exact .free h
termination_by d - i.val
decreasing_by omega

omit [Fintype L] [Fintype R] in
theorem covered (a : Local (graph G d) H (j+d)) (x : L) (b : Fin d) :
    Sum.inr (x,b) ∈ cols H := by
  by_contra f
  let i : Fin (d+1) := ⟨b.val+1,by omega⟩
  have e : i.val = b.val+1 := rfl
  have r := outward a.1 x i (by
    intro y g
    have : i = 0 := (a.1.edge g).1
    rw [this,Fin.val_zero] at e
    omega) (by
      intro c h g
      have bc : b = c := Fin.ext (by omega)
      subst c
      exact f (col g))
  exact a.2 ((r.hit a.1 (show graph G d (x,i) (.inr (x,b)) from ⟨rfl,Or.inr e⟩) f).mono
    (by omega))

theorem root_reach (v : Valid (graph G d) H) {n : ℕ} {x : L}
    (h : Reach G (project H) n x) : Reach (graph G d) H (n+d) (x,0) := by
  induction h with
  | @free n i f =>
    have t := outward v i 0 (fun _ g => f (row (proj.mpr g))) (by simp)
    exact t.mono (by omega)
  | @step n i y z r e a ih =>
    rw [show n+1+d=n+d+1 by omega]
    exact .step ih (show graph G d (i,0) (.inl y) from ⟨rfl,e⟩) (proj.mp a)

theorem projection (a : Local (graph G d) H (j+d)) : Local G (project H) j := by
  apply local_intro (project_valid a.1)
  intro n x y lt r e
  obtain ⟨_,h,_⟩ := a.cover (root_reach a.1 r)
    (show graph G d (x,0) (.inl y) from ⟨rfl,e⟩) (by omega)
  exact (orig a.1 y).mp (col h)

theorem size (v : Valid (graph G d) H) (c : ∀ x b, Sum.inr (x,b) ∈ cols H) :
    H.card = d * Fintype.card L + (project H).card := by
  have eq : cols H = (cols (project H)).disjSum (univ : Finset (L × Fin d)) := by
    ext y
    cases y with
    | inl y => simpa using orig v y
    | inr p => simp [c p.1 p.2]
  rw [← v.nc,eq,card_disjSum,card_univ,Fintype.card_prod,Fintype.card_fin,
    (project_valid v).nc,Nat.mul_comm,add_comm]

def lift (M : Edges L R) (d : ℕ) : Edges (Row L d) (Col L R d) :=
  pairs fun r c => match c with
  | .inl y => r.2 = 0 ∧ (r.1,y) ∈ M
  | .inr (x,b) => r.1 = x ∧ r.2.val = b.val + (if x ∈ rows M then 1 else 0)

@[simp] theorem lift_old {x : L} {i : Fin (d+1)} {y : R} :
    ((x,i),Sum.inl y) ∈ lift M d ↔ i = 0 ∧ (x,y) ∈ M := mem_pairs
@[simp] theorem lift_new {x z : L} {i : Fin (d+1)} {b : Fin d} :
    ((x,i),Sum.inr (z,b)) ∈ lift M d ↔
    x = z ∧ i.val = b.val + (if z ∈ rows M then 1 else 0) := mem_pairs

theorem lift_valid (v : Valid G M) : Valid (graph G d) (lift M d) := by
  constructor
  · rintro ⟨x,i⟩ (y|⟨z,b⟩) a
    · exact ⟨(lift_old.mp a).1,v.edge (lift_old.mp a).2⟩
    obtain ⟨rfl,h⟩ := lift_new.mp a
    exact ⟨rfl,by split at h <;> omega⟩
  · rintro ⟨x,i⟩ (y|⟨z,b⟩) (w|⟨t,c⟩) a h
    · exact congrArg _ (v.left (lift_old.mp a).2 (lift_old.mp h).2)
    · obtain ⟨rfl,g⟩ := lift_old.mp a
      obtain ⟨rfl,he⟩ := lift_new.mp h
      simp [row g] at he
    · obtain ⟨rfl,g⟩ := lift_old.mp h
      obtain ⟨rfl,he⟩ := lift_new.mp a
      simp [row g] at he
    · obtain ⟨rfl,ha⟩ := lift_new.mp a
      obtain ⟨rfl,hh⟩ := lift_new.mp h
      have eq : b = c := Fin.ext (by omega)
      rw [eq]
  · rintro (y|⟨z,b⟩) ⟨x,i⟩ ⟨u,l⟩ a h
    · obtain ⟨rfl,ha⟩ := lift_old.mp a
      obtain ⟨rfl,hh⟩ := lift_old.mp h
      rw [v.right ha hh]
    obtain ⟨rfl,ha⟩ := lift_new.mp a
    obtain ⟨rfl,hh⟩ := lift_new.mp h
    exact Prod.ext rfl (Fin.ext (ha.trans hh.symm))

theorem lift_private (M : Edges L R) (x : L) (b : Fin d) :
    Sum.inr (x,b) ∈ cols (lift M d) := by
  let i : Fin (d+1) := ⟨b.val + (if x ∈ rows M then 1 else 0),by split <;> omega⟩
  exact col ((lift_new (x := x) (i := i)).mpr ⟨rfl,rfl⟩)

@[simp] theorem project_lift (M : Edges L R) (d : ℕ) : project (lift M d) = M := by
  ext ⟨x,y⟩
  simp

theorem lift_size (v : Valid G M) (d : ℕ) :
    (lift M d).card = d * Fintype.card L + M.card := by
  simpa using size (lift_valid (d := d) v) (lift_private M)

theorem free_tip {x : L} {i : Fin (d+1)} (f : (x,i) ∉ rows (lift M d)) :
    x ∉ rows M ∧ i.val = d := by
  have h : x ∉ rows M := by
    intro h
    by_cases hi : i = 0
    · obtain ⟨y,a⟩ := mem_rows.mp h
      exact f (row (lift_old.mpr ⟨hi,a⟩))
    have ip : 0 < i.val := Nat.pos_of_ne_zero (fun e => hi (Fin.ext e))
    let b : Fin d := ⟨i.val-1,by omega⟩
    exact f (row ((lift_new (b := b)).mpr ⟨rfl,by simp only [h, ↓reduceIte, b]; omega⟩))
  refine ⟨h,?_⟩
  by_contra l
  let b : Fin d := ⟨i.val,by omega⟩
  exact f (row ((lift_new (b := b)).mpr ⟨rfl,by simp [h,b]⟩))

theorem lift_distance {n : ℕ} {r : Row L d} (a : Reach (graph G d) (lift M d) n r) :
    d ≤ n + r.2.val ∧ Reach G M (n + r.2.val - d) r.1 := by
  induction a with
  | @free n r f =>
    obtain ⟨h,e⟩ := free_tip f
    exact ⟨by omega,.free h⟩
  | @step n r c u _ e h ih =>
    obtain ⟨x,i⟩ := r
    obtain ⟨z,l⟩ := u
    simp only at ih ⊢
    cases c with
    | inl y =>
      obtain ⟨rfl,b⟩ := (show i = 0 ∧ G x y from e)
      obtain ⟨rfl,p⟩ := lift_old.mp h
      exact ⟨by omega,(ih.2.step b p).mono (by omega)⟩
    | inr p =>
      obtain ⟨t,b⟩ := p
      obtain ⟨rfl,he⟩ := (show x = t ∧ (i.val = b.val ∨ i.val = b.val+1) from e)
      obtain ⟨rfl,hl⟩ := lift_new.mp h
      exact ⟨by omega,ih.2.mono (by omega)⟩

theorem lifting (v : Local G M j) (d : ℕ) : Local (graph G d) (lift M d) (j+d) := by
  apply local_intro (lift_valid v.1)
  rintro n ⟨x,i⟩ (y|⟨z,b⟩) lt r e
  · obtain ⟨rfl,g⟩ := (show i = 0 ∧ G x y from e)
    obtain ⟨l,h⟩ := lift_distance r
    simp only [Fin.val_zero,add_zero] at l h
    obtain ⟨u,p,_⟩ := v.cover h g (by omega)
    exact col ((lift_old (i := (0 : Fin (d+1)))).mpr ⟨rfl,p⟩)
  · exact lift_private M z b

/-- Lemma 1, including zero-length attachments. -/
theorem identity (G : Graph L R) (j d : ℕ) :
    beta (graph G d) (j+d) = d * Fintype.card L + beta G j := by
  obtain ⟨H,a,h⟩ := minimum (graph G d) (j+d)
  obtain ⟨M,b,m⟩ := minimum G j
  have s := size a.1 (covered a)
  have p := (projection a).le
  have l := (lifting b d).le
  rw [lift_size b.1] at l
  omega

theorem perfect (p : HasPerfect G) (d : ℕ) : HasPerfect (graph G d) := by
  obtain ⟨M,v,p⟩ := p
  obtain ⟨l,r⟩ := v.sizes p
  refine ⟨_,lift_valid v,(lift_valid v).full ?_ ?_⟩ <;>
    simp only [lift_size v,Row,Col,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
      Nat.mul_add,Nat.mul_one,← l,← r,Nat.mul_comm d,add_comm]

theorem gap (G : Graph L R) (j d : ℕ) :
    Fintype.card (Row L d) - beta (graph G d) (j+d) = Fintype.card L - beta G j := by
  rw [identity,Fintype.card_prod,Fintype.card_fin,Nat.mul_add,Nat.mul_one,Nat.mul_comm d]
  omega

end PrivatePath
end Matching
