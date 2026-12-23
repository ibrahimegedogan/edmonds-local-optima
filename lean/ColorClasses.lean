module
public import ShortestAug

@[expose] public section
noncomputable section
open Finset Classical
namespace Matching
variable {L R : Type} [Fintype L] [Fintype R]
variable {G : Graph L R} {M N : Edges L R} {j k d : ℕ}

namespace Colors
/-- The ordinary simple complement of a bipartite graph. -/
def adj (G : Graph L R) : (L ⊕ R) → (L ⊕ R) → Prop
  | .inl i,.inl j => i ≠ j
  | .inr i,.inr j => i ≠ j
  | .inl i,.inr j => ¬ G i j
  | .inr j,.inl i => ¬ G i j

variable {C : Type} {f : L ⊕ R → C}
def Proper (G : Graph L R) (f : L ⊕ R → C) := ∀ u v, adj G u v → f u ≠ f v
def Rep (G : Graph L R) (f : L ⊕ R → C) (u : L ⊕ R) :=
  ∀ v, f v ≠ f u → ∃ w, f w = f v ∧ adj G u w
def BColor (G : Graph L R) (f : L ⊕ R → C) :=
  Proper G f ∧ ∀ v, ∃ u, f u = f v ∧ Rep G f u
def count (f : L ⊕ R → C) := (univ.image f).card
def shared (f : L ⊕ R → C) := pairs fun i j => f (.inl i) = f (.inr j)
variable {x : L} {y : R}
@[simp] theorem same : (x,y) ∈ shared f ↔ f (.inl x) = f (.inr y) := mem_pairs

omit [Fintype L] [Fintype R] in
theorem Proper.l (p : Proper G f) : Function.Injective (fun i => f (.inl i)) :=
  fun _ _ e => by_contra fun h => p _ _ (show adj G (.inl _) (.inl _) from h) e
omit [Fintype L] [Fintype R] in
theorem Proper.r (p : Proper G f) : Function.Injective (fun j => f (.inr j)) :=
  fun _ _ e => by_contra fun h => p _ _ (show adj G (.inr _) (.inr _) from h) e

theorem Proper.valid (p : Proper G f) : Valid G (shared f) :=
  ⟨fun i j a => by_contra fun h => p (.inl i) (.inr j) h (same.mp a),
    fun _ _ _ a b => p.r ((same.mp a).symm.trans (same.mp b)),
    fun _ _ _ a b => p.l ((same.mp a).trans (same.mp b).symm)⟩

theorem Proper.size (p : Proper G f) :
    count f + (shared f).card = Fintype.card L + Fintype.card R := by
  let l := fun i => f (.inl i)
  let r := fun j => f (.inr j)
  have u : univ.image f = univ.image l ∪ univ.image r := by
    ext c
    simp only [mem_image,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨i|j,h⟩
      · exact Or.inl ⟨i,h⟩
      · exact Or.inr ⟨j,h⟩
    · rintro (⟨i,h⟩|⟨j,h⟩)
      · exact ⟨.inl i,h⟩
      · exact ⟨.inr j,h⟩
  have e : (rows (shared f)).image l = univ.image l ∩ univ.image r := by
    ext c
    simp only [mem_image,mem_rows,same,mem_univ,true_and,mem_inter]
    constructor
    · rintro ⟨i,⟨j,h⟩,rfl⟩
      exact ⟨⟨_,rfl⟩,⟨_,h.symm⟩⟩
    · rintro ⟨⟨i,rfl⟩,j,h⟩
      exact ⟨i,⟨j,h.symm⟩,rfl⟩
  have a := card_union_add_card_inter (univ.image l) (univ.image r)
  rw [← u,← e,card_image_of_injective _ p.l,p.valid.nr,card_image_of_injective _ p.l,
    card_image_of_injective _ p.r,card_univ,card_univ] at a
  exact a

theorem Proper.repL (p : Proper G f) :
    Rep G f (.inl x) ↔ ∀ j ∈ freeR (shared f), ¬ G x j := by
  constructor
  · intro h j a e
    have n : ∀ i, f (.inl i) ≠ f (.inr j) := by simpa using a
    obtain ⟨i|b,c,g⟩ := h (.inr j) (Ne.symm (n x))
    · exact n i c
    · obtain rfl := p.r c
      exact g e
  · rintro h (i|j) a
    · exact ⟨_,rfl,show x ≠ i from fun t => a (by rw [t])⟩
    by_cases b : j ∈ cols (shared f)
    · obtain ⟨i,s⟩ := mem_cols.mp b
      exact ⟨.inl i,same.mp s,show x ≠ i from fun t => a (by rw [t,same.mp s])⟩
    exact ⟨.inr j,rfl,h _ (free_r.mpr b)⟩

theorem Proper.repR (p : Proper G f) :
    Rep G f (.inr y) ↔ ∀ i ∈ freeL (shared f), ¬ G i y := by
  constructor
  · intro h i a e
    have n : ∀ j, f (.inl i) ≠ f (.inr j) := by simpa using a
    obtain ⟨b|j,c,g⟩ := h (.inl i) (n y)
    · obtain rfl := p.l c
      exact g e
    · exact n j c.symm
  · rintro h (i|j) a
    · by_cases b : i ∈ rows (shared f)
      · obtain ⟨j,s⟩ := mem_rows.mp b
        exact ⟨.inr j,(same.mp s).symm,show y ≠ j from fun t => a (by rw [t,same.mp s])⟩
      exact ⟨.inl i,rfl,h _ (free_l.mpr b)⟩
    · exact ⟨_,rfl,show y ≠ j from fun t => a (by rw [t])⟩

theorem bonomo (p : Proper G f) : BColor G f ↔ Local G (shared f) 2 := by
  rw [small (Or.inr rfl)]
  constructor
  · rintro ⟨_,h⟩
    refine ⟨?_,⟨?_,p.valid.left,p.valid.right⟩⟩
    · intro i a j b
      obtain ⟨x|y,c,r⟩ := h (.inl i)
      · obtain rfl := p.l c
        exact p.repL.mp r j b
      · exact (free_l.mp a (row (same.mpr c.symm))).elim
    · intro i b m
      refine ⟨p.valid.edge m,fun h => free_l.mp h (row m),fun h => free_r.mp h (col m),?_⟩
      intro _ x a y d e g
      obtain ⟨u|v,c,r⟩ := h (.inl i)
      · obtain rfl := p.l c
        exact p.repL.mp r y d g
      · obtain rfl := p.r (c.trans (same.mp m))
        exact p.repR.mp r x a e
  · rintro ⟨clear,v⟩
    have pair (i j) (e : (i,j) ∈ shared f) : Rep G f (.inl i) ∨ Rep G f (.inr j) := by
      rw [p.repL,p.repR]
      by_cases a : ∀ y ∈ freeR (shared f), ¬ G i y
      · exact .inl a
      push Not at a
      obtain ⟨y,b,g⟩ := a
      exact .inr fun x c h => (v.edge e).2.2.2 rfl x c y b h g
    refine ⟨p,?_⟩
    rintro (i|j)
    · by_cases q : i ∈ rows (shared f)
      · obtain ⟨j,s⟩ := mem_rows.mp q
        exact (pair i j s).elim (fun a => ⟨_,rfl,a⟩) (fun b => ⟨_,(same.mp s).symm,b⟩)
      exact ⟨_,rfl,p.repL.mpr (clear i (free_l.mpr q))⟩
    · by_cases q : j ∈ cols (shared f)
      · obtain ⟨i,s⟩ := mem_cols.mp q
        exact (pair i j s).elim (fun a => ⟨_,same.mp s,a⟩) (fun b => ⟨_,rfl,b⟩)
      exact ⟨_,rfl,p.repR.mpr (fun i h => clear i h j (free_r.mpr q))⟩

/-- Give every row its own label. A matched column takes its mate's label. -/
def paint (M : Edges L R) : L ⊕ R → L ⊕ R
  | .inl i => .inl i
  | .inr j => if h : ∃ i, (i,j) ∈ M then .inl (choose h) else .inr j

omit [Fintype R] in
theorem paint_same (v : Valid G M) {i : L} {j : R} :
    paint M (.inl i) = paint M (.inr j) ↔ (i,j) ∈ M := by
  simp only [paint]
  split
  · rename_i h
    rw [Sum.inl.injEq]
    exact ⟨fun eq => eq.symm ▸ choose_spec h,fun e => v.right e (choose_spec h)⟩
  · rename_i h
    exact iff_of_false (by simp) fun e => h ⟨i,e⟩

theorem paint_ok (v : Valid G M) : Proper G (paint M) ∧ shared (paint M) = M := by
  refine ⟨?_,by ext ⟨i,j⟩; rw [same,paint_same v]⟩
  rintro (i|i) (j|j) a e
  · exact a (Sum.inl.inj e)
  · exact a (v.edge ((paint_same v).mp e))
  · exact a (v.edge ((paint_same v).mp e.symm))
  · apply a
    simp only [paint] at e
    split at e <;> split at e
    · rename_i h b
      have p := choose_spec h
      rw [Sum.inl.inj e] at p
      exact v.left p (choose_spec b)
    · contradiction
    · contradiction
    · exact Sum.inr.inj e

abbrev Labels (L R : Type) := (L ⊕ R) → (L ⊕ R)
theorem has_proper (G : Graph L R) :
    ∃ n, ∃ f : Labels L R, Proper G f ∧ count f = n :=
  ⟨_,_,(paint_ok (empty_valid G)).1,rfl⟩
def chi (G : Graph L R) := Nat.find (has_proper G)
def chiB (G : Graph L R) :=
  Nat.findGreatest (fun n => ∃ f : Labels L R, BColor G f ∧ count f = n)
    (Fintype.card L + Fintype.card R)
def total (L R : Type) [Fintype L] [Fintype R] := Fintype.card L + Fintype.card R
def delta (G : Graph L R) := total L R - 2*nu G

theorem chromatic (G : Graph L R) : chi G = total L R - nu G := by
  obtain ⟨M,v,c⟩ := maximum G
  obtain ⟨p,e⟩ := paint_ok v
  have s := p.size
  rw [e,c] at s
  have l : chi G ≤ count (paint M) := Nat.find_min' (has_proper G) ⟨_,p,rfl⟩
  obtain ⟨f,q,b⟩ := Nat.find_spec (has_proper G)
  have z : count f = chi G := b
  have := q.valid.le
  have := q.size
  unfold total
  omega

theorem b_chromatic (G : Graph L R) : chiB G = total L R - beta G 2 := by
  obtain ⟨M,v,c⟩ := minimum G 2
  obtain ⟨p,e⟩ := paint_ok v.1
  have s := p.size
  rw [e,c] at s
  have h : ∃ f : Labels L R, BColor G f ∧ count f = count (paint M) :=
    ⟨_,(bonomo p).mpr (e.symm ▸ v),rfl⟩
  have le : count (paint M) ≤ Fintype.card L + Fintype.card R := by omega
  have l : count (paint M) ≤ chiB G := Nat.le_findGreatest le h
  obtain ⟨f,q,b⟩ := Nat.findGreatest_spec (P := fun n =>
    ∃ f : Labels L R, BColor G f ∧ count f = n) le h
  have z : count f = chiB G := b
  have := ((bonomo q.1).mp q).le
  have := q.1.size
  unfold total
  omega

theorem gap (G : Graph L R) : chiB G - chi G = nu G - beta G 2 := by
  obtain ⟨M,v,c⟩ := maximum G
  have := v.fr
  have := beta_le_nu G 2
  rw [b_chromatic,chromatic]
  unfold total
  omega

theorem above (G : Graph L R) (a : ℕ) (h : a ≤ nu G) :
    chi G + a ≤ chiB G ↔ beta G 2 ≤ nu G - a := by
  obtain ⟨M,v,c⟩ := maximum G
  have := v.fr
  have := beta_le_nu G 2
  rw [b_chromatic,chromatic]
  unfold total
  omega

theorem test_gap (G : Graph L R) (a : ℕ) (h : a ≤ nu G) :
    chi G + a ≤ chiB G ↔
    ∃ X Y, X.card = Fintype.card L - nu G + a ∧ Y.card = Fintype.card R - nu G + a ∧
      X.card + Y.card = delta G + 2*a ∧ Test G 2 X Y := by
  rw [above _ _ h, exposed G (.inr rfl) h]
  obtain ⟨N,v,c⟩ := maximum G
  have := v.fr
  have := v.fc
  unfold delta total
  constructor
  · rintro ⟨X,Y,l,r,t⟩
    exact ⟨X,Y,l,r,by omega,t⟩
  · rintro ⟨X,Y,l,r,_,t⟩
    exact ⟨X,Y,l,r,t⟩
end Colors
end Matching
