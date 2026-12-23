module
public import SmallBudgets

@[expose] public section
noncomputable section
open Classical Finset
namespace Blossom
variable {V : Type} {G : SimpleGraph V}

variable {x y a b : V} {P M : Reln V} {p : List V}
variable [Fintype V]

/-- New undirected edges in P. The image identifies the two orientations. -/
def fresh (P M : Reln V) : Finset (Sym2 V) :=
  (univ.filter fun uv : V × V => P uv.1 uv.2 ∧ ¬ M uv.1 uv.2).image
    (fun uv => s(uv.1,uv.2))

theorem freshEdge (q : P a b) (l : ¬ M a b) : s(a,b) ∈ fresh P M :=
  mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,q,l⟩,rfl⟩

theorem slidePrice (P M : Reln V) (x a : V) :
    (fresh P M).card ≤ (fresh P (slide M x a)).card + 1 := by
  have sub : fresh P M ⊆ insert s(x,a) (fresh P (slide M x a)) := by
    intro e he
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp he
    obtain ⟨g,t⟩ : P i j ∧ ¬ M i j := (mem_filter.mp h).2
    by_cases q : s(i,j) = s(x,a)
    · exact mem_insert.mpr (Or.inl q)
    exact mem_insert_of_mem (freshEdge g (fun u =>
      (Or.elim u (fun r => t r.1) (fun f => q (Sym2.eq_iff.mpr f)))))
  exact (card_le_card sub).trans (card_insert_le _ _)

theorem closePair (h : Near G M x y) (g : G.Adj x y) :
    ∃ P, PM G Set.univ P ∧ (fresh P M).card ≤ 1 := by
  let B : Reln V := fun u v => u = x ∧ v = y ∨ u = y ∧ v = x
  have l := h.ne
  have one : PM G {x,y} B := by
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact g
      exact g.symm
    · intro u v e; unfold B at *; grind
    · intro u v w e f; unfold B at *; grind
    intro u
    simp [supp,B,exists_or]
  have pm := h.pm.combine one (by
    apply Set.disjoint_left.mpr
    intro i t s; exact (show i = x ∨ i = y from s).elim t.1 t.2)
  have eq : except x y ∪ ({x,y} : Set V) = Set.univ := by
    ext i; simp [except]; grind
  rw [eq] at pm
  refine ⟨_,pm,?_⟩
  have sub : fresh (join M B) M ⊆ {s(x,y)} := by
    intro e he
    obtain ⟨⟨u,v⟩,t,rfl⟩ := mem_image.mp he
    obtain ⟨p,f⟩ : (M u v ∨ B u v) ∧ ¬ M u v := (mem_filter.mp t).2
    exact mem_singleton.mpr (Sym2.eq_iff.mpr (p.resolve_left f))
  exact (card_le_card sub).trans (card_singleton _).le

/-- Successively slide the hole along a simple augmentation, then close the last edge. -/
theorem flipBound (h : Near G M x y) (r : Aug G M x y p) :
    ∃ P, PM G Set.univ P ∧ 2*(fresh P M).card ≤ p.length+2 := by
  induction p using List.twoStepInduction generalizing M x with
  | nil =>
    obtain ⟨P,v,l⟩ := closePair h (by simpa using r.1.chain)
    exact ⟨_,v,by simp; omega⟩
  | singleton => cases r.2
  | cons_cons a b p ih =>
    have s := r.1
    cases r.2 with
    | step g e t =>
      have u := h.move g e
      have a0 : a ∉ p := fun i => (List.nodup_cons.mp (List.nodup_cons.mp s.simple).2).1 (by simp [i])
      have w : Steps G (slide M x a) b p :=
        t.map (fun _ _ _ _ z => z) (fun i hi j hj z =>
          Or.inl ⟨z,fun l => a0 (l ▸ hi),fun l => a0 (l ▸ hj)⟩)
      obtain ⟨P,v,l⟩ := ih u ⟨s.tail,w⟩
      have := slidePrice P M x a
      exact ⟨_,v,by simp only [List.length_cons]; omega⟩

omit [Fintype V] in
theorem commonAvoid {i j : V} (h : Near G M x y) (u : PM G Set.univ P)
    (g : P x a) (q : P i j) (r : M i j) : i ≠ a ∧ j ≠ a := by
  have aux {i j} (v : P i j) (w : M i j) (t : i = a) : False := by
    subst i
    have l := u.uniq v (u.sym g)
    subst j
    exact h.free _ (h.pm.sym w)
  exact ⟨aux q r,aux (u.sym q) (h.pm.sym r)⟩

theorem freshSmaller (h : Near G M x y) (u : PM G Set.univ P) (g : P x a) :
    (fresh P (slide M x a)).card < (fresh P M).card := by
  have sub : fresh P (slide M x a) ⊆ fresh P M := by
    intro e he
    obtain ⟨⟨i,j⟩,t,rfl⟩ := mem_image.mp he
    obtain ⟨q,l⟩ : P i j ∧ ¬ slide M x a i j := (mem_filter.mp t).2
    exact freshEdge q (fun r => l (Or.inl ⟨r,commonAvoid h u g q r⟩))
  apply card_lt_card
  refine ⟨sub,fun rev => ?_⟩
  obtain ⟨⟨i,j⟩,m,eq⟩ := mem_image.mp (rev (freshEdge g (h.free _)))
  have f : ¬ slide M x a i j := (mem_filter.mp m).2.2
  exact f (Or.inr (Sym2.eq_iff.mp eq))

/-- Follow P from the hole. The path avoids all edges common to both matchings,
    so the recursive tail cannot revisit either end of the newly shared edge. -/
theorem follow {M : Reln V} {x : V} (h : Near G M x y) (u : PM G Set.univ P) :
    ∃ p, Aug G M x y p ∧ p.length+2 ≤ 2*(fresh P M).card ∧
      ∀ i ∈ p, ∀ j, M i j → ¬ P i j := by
  obtain ⟨a,g⟩ := (u.covers x).mpr (Set.mem_univ _)
  by_cases ay : a = y
  · subst a
    have pos := card_pos.mpr (show (fresh P M).Nonempty from ⟨_,freshEdge g (h.free _)⟩)
    exact ⟨[],direct (u.edge g) M,by simp only [List.length_nil]; omega,by simp⟩
  obtain ⟨b,e⟩ := (h.pm.covers a).mpr ⟨(u.edge g).ne.symm,ay⟩
  have v := h.move (u.edge g) e
  obtain ⟨p,r,l,avoid⟩ := follow v u
  have xp : x ∉ p := fun m => avoid x m a (Or.inr (Or.inl ⟨rfl,rfl⟩)) g
  have ap : a ∉ p := fun m => avoid a m x (Or.inr (Or.inr ⟨rfl,rfl⟩)) (u.sym g)
  obtain ⟨⟨ax,_⟩,⟨bx,_⟩⟩ := h.pm.ends e
  have s : Path G x y (a::b::p) :=
    ⟨List.nodup_cons.mpr ⟨by simp [ax.symm,bx.symm,h.ne,xp],
       List.nodup_cons.mpr ⟨by simp [(h.pm.edge e).ne,ay,ap], r.1.simple⟩⟩,
     List.isChain_cons_cons.mpr ⟨u.edge g,List.isChain_cons_cons.mpr ⟨h.pm.edge e,r.1.chain⟩⟩⟩
  have t : Steps G M b p := by
    apply r.2.map (fun _ _ _ _ z => z)
    rintro i hi j _ (z|z|z)
    · exact z.1
    · exact (xp (z.1 ▸ hi)).elim
    exact (ap (z.1 ▸ hi)).elim
  have price := freshSmaller h u g
  refine ⟨_,⟨s,.step (u.edge g) e t⟩,by simp only [List.length_cons]; omega,?_⟩
  intro i hi j m q
  have f := commonAvoid h u g q m
  rcases List.mem_cons.mp hi with eq|hi
  · exact f.1 eq
  rcases List.mem_cons.mp hi with rfl|hi
  · exact f.2 (h.pm.uniq m (h.pm.sym e))
  exact avoid i hi j (Or.inl ⟨m,f⟩) q
termination_by (fresh P M).card
decreasing_by exact freshSmaller h u g

/-- Every finite sublevel of the cost is exactly the corresponding PM weight test. -/
theorem costIdentity (h : Near G M x y) (k : ℕ) :
    ell G M x y ≤ ↑k ↔ ∃ P, PM G Set.univ P ∧ (fresh P M).card ≤ k := by
  rw [ell_le]
  constructor
  · rintro ⟨p,r,l⟩
    obtain ⟨_,q,b⟩ := flipBound h r
    exact ⟨_,q,by omega⟩
  rintro ⟨_,u,b⟩
  obtain ⟨p,r,l,_⟩ := follow h u
  exact ⟨_,r,by omega⟩

theorem minimumCost (h : Near G M x y) (existsPM : ∃ P, PM G Set.univ P) :
    ∃ P, PM G Set.univ P ∧ ell G M x y = ↑(fresh P M).card ∧
      ∀ Q, PM G Set.univ Q → (fresh P M).card ≤ (fresh Q M).card := by
  obtain ⟨P,u⟩ := existsPM
  have yes := (costIdentity h _).mpr ⟨_,u,le_refl (fresh P M).card⟩
  have finite : ∃ k, Short G M x y k := ⟨_,ell_le.mp yes⟩
  obtain ⟨Q,q,b⟩ := (costIdentity h _).mp (ell_le.mpr (Nat.find_spec finite))
  have low (R) (r : PM G Set.univ R) : Nat.find finite ≤ (fresh R M).card :=
    Nat.find_min' finite (ell_le.mp ((costIdentity h _).mpr ⟨_,r,le_rfl⟩))
  refine ⟨_,q,?_,fun _ r => b.trans (low _ r)⟩
  unfold ell
  rw [dite_eq_left finite,le_antisymm b (low Q q)]

end Blossom
