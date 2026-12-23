module
public import RepairCost

@[expose] public section
noncomputable section
open Classical Finset
namespace Blossom

variable {V : Type} {G : SimpleGraph V} {M N : Reln V} {x y : V} {p : List V} {k : ℕ}

/-- The walk oracle keeps both parity tests but drops vertex distinctness. -/
structure WalkAug (G : SimpleGraph V) (M : Reln V) (x y : V) (p : List V) : Prop where
  chain : (x :: (p ++ [y])).IsChain G.Adj
  steps : Steps G M x p
  alt : Alternates M y x p

def WalkShort (G : SimpleGraph V) (M : Reln V) (x y : V) (k : ℕ) :=
  ∃ p, WalkAug G M x y p ∧ p.length+1 ≤ 2*k-1

theorem Short.walk (h : Near G M x y) (s : Short G M x y k) : WalkShort G M x y k := by
  obtain ⟨p,r,l⟩ := s
  exact ⟨p,⟨r.1.chain,r.2,alternating h.pm.toValid (fun _ e => (h.pm.ends e).2.2 rfl) r⟩,l⟩

theorem shortWalkSimple (h : Near G M x y) (w : WalkAug G M x y p)
    (l : p.length ≤ 4) : Aug G M x y p := by
  obtain ⟨chain,s,t⟩ := w
  cases s with
  | done => exact direct (by simpa using chain) M
  | @step _ a b p g e s =>
    have u := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp chain).2).2
    cases s with
    | done => exact twoSteps h g e (by simpa using u)
    | @step _ c d p m q s =>
      have eq : p = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at l; omega)
      subst p
      have r := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp u).2).2
      apply threeSteps h g e m q (by simpa using r)
      cases t with
      | step _ _ t => cases t; assumption

theorem walkThroughThree (h : Near G M x y) (l : k ≤ 3) :
    WalkShort G M x y k ↔ Short G M x y k := by
  refine ⟨?_,Short.walk h⟩
  rintro ⟨p,w,b⟩
  exact ⟨_,shortWalkSimple h w (by omega),b⟩

/-- The first two pairs move the hole to an exposable vertex, so even
    a third pair that repeats a vertex cannot reach C. -/
theorem walkFourCore [Fintype V] (h : Near G M x y) (w : WalkAug G M x y p)
    (l : p.length ≤ 6) : ∀ v ∈ p, v ∈ core G y := by
  obtain ⟨_,s,t⟩ := w
  cases s with
  | done => simp
  | @step _ a b p g e s =>
    have ha := nextCore h.exposed g
    have hb := coreClosed h e ha
    have m := h.move g e
    cases s with
    | done => simp [ha,hb]
    | @step _ c d p r q s =>
      have hc := nextCore m.exposed r
      have hd := coreClosed h q hc
      have diff : ¬ M b c := by
        cases t with
        | step _ _ t => cases t; assumption
      have ca : c ≠ a := fun f => diff (f ▸ h.pm.sym e)
      have da : d ≠ a := fun f => r.ne (h.pm.uniq e (f ▸ h.pm.sym q : M a c))
      have n := m.move r (show slide M x a c d from Or.inl ⟨q,ca,da⟩)
      cases s with
      | done => simp [ha,hb,hc,hd]
      | @step _ u v p dv z s =>
        have eq : p = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at l; omega)
        subst p
        have hu := nextCore n.exposed dv
        have hv := coreClosed h z hu
        simp [ha,hb,hc,hd,hu,hv]

theorem walkTransfer (h : Near G M x y) (u : Near G N x y) (w : WalkAug G M x y p)
    (same : ∀ i ∈ p, ∀ j ∈ p, M i j → N i j) : WalkAug G N x y p := by
  refine ⟨w.chain,w.steps.map (fun _ _ _ _ e => e) same,?_⟩
  have t := w.alt
  have v := h.pm.toValid
  have z := u.pm.toValid
  have free : ∀ i, ¬ N i y := fun _ e => (u.pm.ends e).2.2 rfl
  clear h u w
  induction t with
  | last => exact .last (free _)
  | @step x a b p g e _ ih =>
    have r := same _ (by simp) _ (by simp) e
    exact .step (fun q => g ((z.uniq (z.sym q) r) ▸ v.sym e)) r
      (ih (fun i hi j hj => same i (by simp [hi]) j (by simp [hj])))

variable [Fintype V]

theorem longCore (h : Near G M x y) (pm : ∃ P, PM G Set.univ P)
    (no : ¬ Short G M x y k) :
    2*(k+1) ≤ (core G y).toFinset.card := by
  obtain ⟨_,u⟩ := pm
  obtain ⟨p,r,_,_⟩ := follow h u
  have big : ¬ p.length+1 ≤ 2*k-1 := fun t => no ⟨_,r,t⟩
  have par := r.2.even
  have sub : (x :: (p ++ [y])).toFinset ⊆ (core G y).toFinset :=
    fun _ l => Set.mem_toFinset.mpr (noLeak h r _ (List.mem_toFinset.mp l))
  have b := card_le_card sub
  rw [List.toFinset_card_of_nodup r.1.simple,List.length_cons,List.length_append,
    List.length_singleton] at b
  omega

theorem walkErrorLower (h : Near G M x y) (pm : ∃ P, PM G Set.univ P)
    (yes : WalkShort G M x y k) (no : ¬ Short G M x y k) :
    4 ≤ k ∧ 10 ≤ Fintype.card V := by
  have b : 3 < k := lt_of_not_ge fun l => no ((walkThroughThree h l).mp yes)
  have lim := (longCore h pm no).trans (card_le_univ _)
  omega

/-- A changed pair and the new mates of its two endpoints give four vertices. -/
theorem changedPair {a b : V} (h : Near G M x y) (u : Near G N x y)
    (e : M a b) (diff : ¬ N a b) (ha : a ∈ C G y) :
    4 ≤ (C G y).toFinset.card := by
  obtain ⟨c,q⟩ := (u.pm.covers _).mpr (h.pm.ends e).1
  obtain ⟨d,r⟩ := (u.pm.covers _).mpr (h.pm.ends e).2
  have hb := separation h e ha
  have hc := separation u q ha
  have hd := separation u r hb
  have ab := (h.pm.edge e).ne
  have ac := (u.pm.edge q).ne
  have bd := (u.pm.edge r).ne
  have ad : a ≠ d := fun l => diff (l ▸ u.pm.sym r)
  have bc : b ≠ c := fun l => diff (l ▸ q)
  have cd : c ≠ d := fun l => ab (u.pm.uniq (u.pm.sym q) (l ▸ u.pm.sym r : N c b))
  have sub : ({a,b,c,d} : Finset V) ⊆ (C G y).toFinset := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    apply Set.mem_toFinset.mpr
    rcases hi with rfl|rfl|rfl|rfl <;> assumption
  simpa [ab,ac,ad,bc,bd,cd] using card_le_card sub

/-- A switch confined to C can change a walk decision only at budget at least
    five and order at least sixteen, assuming the graph has a perfect matching. -/
theorem switchLower (h : Near G M x y) (u : Near G N x y)
    (pm : ∃ P, PM G Set.univ P) (eq : restrict M (core G y) = restrict N (core G y))
    (yes : WalkShort G M x y k) (no : ¬ WalkShort G N x y k) :
    5 ≤ k ∧ 16 ≤ Fintype.card V := by
  have same {a b} (e : M a b) (l : a ∈ core G y) : N a b := by
    have r : restrict M (core G y) a b := ⟨e,l,coreClosed h e l⟩
    rw [eq] at r
    exact r.1
  have long : ¬ Short G M x y k := by
    rintro ⟨p,r,l⟩
    apply no
    apply Short.walk u
    apply Exists.intro p
    rw [samePaths h,eq,← samePaths u] at r
    exact ⟨r,l⟩
  obtain ⟨p,w,l⟩ := yes
  have dif : ¬ ∀ i ∈ p, ∀ j ∈ p, M i j → N i j :=
    fun t => no ⟨p,walkTransfer h u w t,l⟩
  push Not at dif
  obtain ⟨a,ha,b,_,e,t⟩ := dif
  have out : a ∈ C G y := fun m => t (same e m)
  have big : 4 < k := lt_of_not_ge fun s => out (walkFourCore h w (by omega) _ ha)
  have dis : Disjoint (core G y).toFinset (C G y).toFinset :=
    disjoint_left.mpr fun _ i j => (Set.mem_toFinset.mp j) (Set.mem_toFinset.mp i)
  have bound := card_le_univ ((core G y).toFinset ∪ (C G y).toFinset)
  rw [card_union_of_disjoint dis] at bound
  have := changedPair h u e t out
  have := longCore h pm long
  omega

end Blossom
