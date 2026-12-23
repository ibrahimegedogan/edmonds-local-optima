module
public import PathCore

@[expose] public section
noncomputable section
open Classical Finset
namespace Blossom
variable {V : Type} {G : SimpleGraph V}

variable {x y a b c d : V} {M : Reln V} {k : ℕ}

def two (G : SimpleGraph V) (M : Reln V) (x y : V) :=
  ∃ a b, G.Adj x a ∧ M a b ∧ G.Adj b y

/-- An edge between a mate of an x-neighbour and a mate of a y-neighbour. -/
def conflict (G : SimpleGraph V) (M : Reln V) (x y : V) :=
  ∃ a b c d, G.Adj x a ∧ M a b ∧ G.Adj b c ∧ M c d ∧ G.Adj d y

theorem direct (g : G.Adj x y) (M : Reln V) : Aug G M x y [] :=
  ⟨⟨by simp [g.ne],by simpa using g⟩,.done⟩

theorem twoSteps (h : Near G M x y) (l : G.Adj x a) (p : M a b) (r : G.Adj b y) :
    Aug G M x y [a,b] := by
  have g := h.pm.edge p
  obtain ⟨⟨ax,ay⟩,⟨bx,by'⟩⟩ := h.pm.ends p
  exact ⟨⟨by simp [h.ne,ax.symm,bx.symm,ay,by',g.ne],
    by simp [List.isChain_cons_cons,l,g,r]⟩,.step l p .done⟩

theorem threeSteps (h : Near G M x y) (l : G.Adj x a) (p : M a b) (m : G.Adj b c)
    (q : M c d) (r : G.Adj d y) (diff : ¬ M b c) : Aug G M x y [a,b,c,d] := by
  obtain ⟨⟨ax,ay⟩,⟨bx,by'⟩⟩ := h.pm.ends p
  obtain ⟨⟨cx,cy⟩,⟨dx,dy⟩⟩ := h.pm.ends q
  have g := h.pm.edge p
  have f := h.pm.edge q
  have ac : a ≠ c := fun e => diff (e ▸ h.pm.sym p)
  have ad : a ≠ d := fun e => m.ne (h.pm.uniq p (e ▸ h.pm.sym q : M a c))
  have bd : b ≠ d := fun e => diff (e ▸ h.pm.sym q)
  exact ⟨⟨by simp [h.ne,ax.symm,bx.symm,cx.symm,dx.symm,ay,by',cy,dy,
      g.ne,f.ne,ac,ad,bd,m.ne],by simp [List.isChain_cons_cons,l,g,m,f,r]⟩,
      .step l p (.step m q .done)⟩

theorem oneTest (G : SimpleGraph V) (M : Reln V) (x y : V) :
    (1 : ℕ∞) < ell G M x y ↔ ¬ G.Adj x y := by
  change (↑(1 : ℕ) : ℕ∞) < _ ↔ _
  rw [← not_le,ell_le]
  apply not_congr
  constructor
  · rintro ⟨_|⟨i,t⟩,h,l⟩
    · simpa using h.1.chain
    simp at l
  exact fun e => ⟨[],direct e M,le_rfl⟩

theorem twoTest (h : Near G M x y) :
    (2 : ℕ∞) < ell G M x y ↔ ¬ G.Adj x y ∧ ¬ two G M x y := by
  change (↑(2 : ℕ) : ℕ∞) < _ ↔ _
  rw [← not_le,ell_le,← not_or]
  apply not_congr
  constructor
  · rintro ⟨p,⟨u,s⟩,l⟩
    cases s with
    | done => exact Or.inl (by simpa using u.chain)
    | @step _ a b t e p s =>
      have en := s.even
      simp only [List.length_cons] at l
      have eq : t = [] := List.length_eq_zero_iff.mp (by omega)
      subst t
      exact Or.inr ⟨a,b,e,p,by simpa using u.tail.chain⟩
  rintro (g|⟨a,b,l,p,r⟩)
  · exact ⟨[],direct g M,by simp⟩
  exact ⟨_,twoSteps h l p r,le_rfl⟩

theorem rectangle (h : Near G M x y) (ne : ¬ G.Adj x y) :
    (3 : ℕ∞) < ell G M x y ↔ ¬ conflict G M x y := by
  change (↑(3 : ℕ) : ℕ∞) < _ ↔ _
  rw [← not_le,ell_le]
  apply not_congr
  constructor
  · rintro ⟨p,⟨u,s⟩,l⟩
    cases s with
    | done => exact (ne (by simpa using u.chain)).elim
    | @step _ a b t e p s =>
      cases s with
      | done => exact ⟨a,b,a,b,e,p,(h.pm.edge p).symm,p,by simpa using u.tail.chain⟩
      | @step _ c d t g q s =>
        have en := s.even
        simp only [List.length_cons] at l
        have eq : t = [] := List.length_eq_zero_iff.mp (by omega)
        subst t
        exact ⟨a,b,c,d,e,p,g,q,by simpa using u.tail.tail.chain⟩
  rintro ⟨a,b,c,d,l,p,m,q,r⟩
  by_cases e : M b c
  · have f := h.pm.uniq q (h.pm.sym e)
    subst d
    exact ⟨_,twoSteps h l p r,by simp⟩
  exact ⟨_,threeSteps h l p m q r e,le_rfl⟩

def prune (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬ (G.Adj x a ∧ G.Adj b y) ∧ ¬ (G.Adj x b ∧ G.Adj a y)
  symm := ⟨fun _ _ t => ⟨t.1.symm,t.2.2,t.2.1⟩⟩
  loopless := ⟨fun _ t => t.1.ne rfl⟩

theorem deletion (ne : x ≠ y) (G : SimpleGraph V) :
    (∃ M, Near G M x y ∧ (2 : ℕ∞) < ell G M x y) ↔
    ¬ G.Adj x y ∧ ∃ M, PM (prune G x y) (except x y) M := by
  constructor
  · rintro ⟨M,h,l⟩
    obtain ⟨g,t⟩ := (twoTest h).mp l
    exact ⟨g,M,⟨fun a b e => ⟨h.pm.edge e,fun f => t ⟨a,b,f.1,e,f.2⟩,
      fun f => t ⟨b,a,f.1,h.pm.sym e,f.2⟩⟩,h.pm.sym,h.pm.uniq⟩,h.pm.covers⟩
  rintro ⟨g,M,h⟩
  have q : Near G M x y := ⟨ne,⟨⟨fun _ _ e => (h.edge e).1,h.sym,h.uniq⟩,h.covers⟩⟩
  exact ⟨M,q,(twoTest q).mpr ⟨g,fun ⟨_,_,l,p,r⟩ => (h.edge p).2.1 ⟨l,r⟩⟩⟩

theorem Within.step (h : Within G x a k) (e : G.Adj a b) : Within G x b (k+1) := by
  rcases h with rfl|⟨p,t,l⟩
  · exact Or.inr ⟨[],(direct e (fun _ _ => False)).1,by simp⟩
  by_cases s : x = b
  · exact Or.inl s
  by_cases q : b ∈ p
  · obtain ⟨p,u,rfl⟩ := List.append_of_mem q
    refine Or.inr ⟨_,t.cut.1,?_⟩
    simp only [List.length_append,List.length_cons] at l
    omega
  refine Or.inr ⟨p ++ [a],⟨?_,?_⟩,by simp; omega⟩
  · have v : ((x :: (p ++ [a])) ++ [b]).Nodup := by
      rw [List.nodup_append]
      exact ⟨t.simple,by simp,by simp [s]; grind⟩
    exact v
  · rw [List.append_assoc,List.singleton_append,List.isChain_cons_split]
    exact ⟨t.chain,by simpa using e⟩

theorem far (d : x ∈ D G y) (l : ¬ Within G y x (2*k-1)) :
    ∃ M, Near G M x y ∧ (k : ℕ∞) < ell G M x y := by
  obtain ⟨M,h⟩ := d
  refine ⟨M,h,?_⟩
  rw [← not_le,ell_le]
  rintro ⟨p,r,b⟩
  exact l (Or.inr ⟨_,r.1.turn,by simpa using b⟩)

/-- The no-far-pair branch only needs the radius in the ambient graph. -/
theorem pivot [Fintype V] (G : SimpleGraph V) (y : V) (k : ℕ) (pos : 0 < k) :
    (∃ x ∈ D G y, ¬ Within G y x (2*k-1) ∧
      ∃ M, Near G M x y ∧ (k : ℕ∞) < ell G M x y) ∨
    ((∀ v ∈ core G y, Within G y v (2*k)) ∧
     ((∃ x M, Near G M x y ∧ (k : ℕ∞) < ell G M x y) ↔
       ∃ x ∈ D G y, ∃ N, PM G (except x y ∩ core G y) N ∧
         (k : ℕ∞) < ell (inside G (core G y)) N x y)) := by
  by_cases h : ∀ v ∈ D G y, Within G y v (2*k-1)
  · right
    refine ⟨?_,?_⟩
    · rintro v ((d|⟨_,_,u,d,e⟩)|r)
      · rcases h _ d with l|⟨p,t,b⟩
        · exact Or.inl l
        exact Or.inr ⟨p,t,by omega⟩
      · simpa only [Nat.sub_add_cancel (show 1 ≤ 2*k by omega)] using (h _ d).step e
      exact Or.inl (Eq.symm r)
    constructor
    · rintro ⟨x,M,m,z⟩
      exact ⟨x,m.exposed,_,(restriction m).1,z.trans_eq (restriction m).2⟩
    rintro ⟨x,d,N,m,z⟩
    obtain ⟨M,q,e⟩ := (attainable d _).mpr ⟨N,m,rfl⟩
    exact ⟨_,_,q,by rw [e]; exact z⟩
  push Not at h
  obtain ⟨x,d,l⟩ := h
  exact Or.inl ⟨_,d,l,far d l⟩

end Blossom
