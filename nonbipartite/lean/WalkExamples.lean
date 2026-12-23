module
public import WalkLimits

@[expose] public section
namespace Blossom
namespace Examples

variable {n : ℕ} {G : SimpleGraph (Fin n)} {m : Fin n → Fin n} {x y : Fin n}

def pairs (m : Fin n → Fin n) : Reln (Fin n) := fun a b => m a = b ∧ a ≠ b

theorem matching (ne : x ≠ y) (inv : ∀ i, m (m i) = i)
    (fixed : ∀ i, m i = i ↔ i = x ∨ i = y)
    (edge : ∀ i, m i ≠ i → G.Adj i (m i)) : Near G (pairs m) x y := by
  refine ⟨ne,⟨⟨?_,?_,?_⟩,?_⟩⟩
  · rintro i _ ⟨rfl,t⟩
    exact edge i t.symm
  · rintro i _ ⟨rfl,t⟩
    exact ⟨inv i,t.symm⟩
  · exact fun _ _ _ l r => l.1.symm.trans r.1
  intro i
  change (∃ j, m i = j ∧ i ≠ j) ↔ i ≠ x ∧ i ≠ y
  simp only [exists_eq_left',ne_eq,eq_comm (a := i) (b := m i),fixed,not_or]

/-- Enumerate the interiors of alternating walks, including repetitions. -/
def walks (E : Fin n → Fin n → Bool) (m : Fin n → Fin n) (y : Fin n) :
    ℕ → Fin n → List (List (Fin n))
  | 0, _ => []
  | k+1, x =>
    (if E x y = true ∧ m x ≠ y then [[]] else []) ++
    (List.finRange n).flatMap (fun a =>
      if E x a = true ∧ m x ≠ a ∧ m a ≠ a then
        (walks E m y k (m a)).map (fun p => a :: m a :: p)
      else [])

variable {E : Fin n → Fin n → Bool} {k : ℕ} {p : List (Fin n)}

theorem enumerate (adj : ∀ a b, G.Adj a b ↔ E a b = true)
    (h : Valid G (pairs m)) :
    p ∈ walks E m y k x ↔ WalkAug G (pairs m) x y p ∧ p.length+1 ≤ 2*k-1 := by
  induction k generalizing x p with
  | zero => simp [walks]
  | succ k ih =>
    rw [walks,List.mem_append,List.mem_flatMap]
    have odd {a b : Fin n} (e : G.Adj a b) : ¬ pairs m a b ↔ m a ≠ b :=
      ⟨fun g l => g ⟨l,e.ne⟩,fun g l => g l.1⟩
    simp only [List.mem_finRange,true_and]
    constructor
    · rintro (l|⟨a,l⟩)
      · split_ifs at l <;> simp at l
        subst p
        have e : G.Adj x y := (adj _ _).mpr (by tauto)
        exact ⟨⟨by simpa using e,.done,.last ((odd e).mpr (by tauto))⟩,by simp; omega⟩
      split_ifs at l <;> try contradiction
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp l
      obtain ⟨w,b⟩ := ih.mp mq
      have e : G.Adj x a := (adj _ _).mpr (by tauto)
      have f : pairs m a (m a) := ⟨rfl,Ne.symm (by tauto)⟩
      exact ⟨⟨List.isChain_cons_cons.mpr ⟨e,List.isChain_cons_cons.mpr ⟨h.edge f,w.chain⟩⟩,
        .step e f w.steps,.step ((odd e).mpr (by tauto)) f w.alt⟩,
        by simp only [List.length_cons]; omega⟩
    rintro ⟨⟨c,s,t⟩,l⟩
    cases s with
    | done =>
      have e : G.Adj x y := by simpa using c
      have f : m x ≠ y := (odd e).mp (by cases t; assumption)
      left
      simp [(adj _ _).mp e,f]
    | @step _ a b p g e s =>
      right
      have f : m x ≠ a := (odd g).mp (by cases t; assumption)
      obtain ⟨rfl,a0⟩ := e
      refine ⟨a,?_⟩
      rw [ite_eq_left ⟨(adj _ _).mp g,f,a0.symm⟩]
      apply List.mem_map.mpr
      refine ⟨p,ih.mpr ⟨⟨(List.isChain_cons_cons.mp
        (List.isChain_cons_cons.mp c).2).2,s,by cases t; assumption⟩,?_⟩,rfl⟩
      simp only [List.length_cons] at l
      omega

/-- The ten-vertex path plus the two chords in §2.1. -/
def edge10 (a b : Fin 10) : Bool :=
  decide (a.val+1 = b.val ∨ b.val+1 = a.val ∨
    (a = 1 ∧ b = 9) ∨ (a = 9 ∧ b = 1) ∨ (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2))

def ten : SimpleGraph (Fin 10) where
  Adj a b := edge10 a b
  symm := by constructor; intro a b; simp [edge10]; tauto
  loopless := by constructor; intro a; simp [edge10]; omega

def stem (i : Fin 10) : Fin 10 := ([0,2,1,4,3,6,5,8,7,9] : List (Fin 10))[i.val]'i.isLt

theorem stemNear : Near ten (pairs stem) 0 9 :=
  matching (by decide) (by decide) (by decide)
    (show ∀ i, stem i ≠ i → edge10 i (stem i) = true by decide)

theorem tenWalks : walks edge10 stem 9 4 0 = [[1,2,3,4,2,1],[1,2,4,3,2,1]] := by decide

theorem certify (adj : ∀ a b, G.Adj a b ↔ E a b = true)
    (h : Near G (pairs m) x y)
    (neg : ∀ q ∈ walks E m y k x, ¬ (x :: (q ++ [y])).Nodup)
    (wit : p ∈ walks E m y (k+1) x) (nodup : (x :: (p ++ [y])).Nodup) :
    ell G (pairs m) x y = ↑(k+1) ∧ ∃ P, PM G Set.univ P := by
  classical
  obtain ⟨w,b⟩ := (enumerate adj h.pm.toValid).mp wit
  have pos : Aug G (pairs m) x y p := ⟨⟨nodup,w.chain⟩,w.steps⟩
  have no : ¬ Short G (pairs m) x y k := by
    rintro ⟨q,r,l⟩
    have u : WalkAug G (pairs m) x y q :=
      ⟨r.1.chain,r.2,alternating h.pm.toValid (fun _ e => (h.pm.ends e).2.2 rfl) r⟩
    exact neg q ((enumerate adj h.pm.toValid).mpr ⟨u,l⟩) r.1.simple
  obtain ⟨P,pm,_⟩ := flipBound h pos
  refine ⟨?_,P,pm⟩
  have s : Short G (pairs m) x y (k+1) := ⟨_,pos,b⟩
  have ex : ∃ j, Short G (pairs m) x y j := ⟨_,s⟩
  have l := Nat.find_min' ex s
  have big : k < Nat.find ex := by
    by_contra! small
    obtain ⟨q,r,t⟩ := Nat.find_spec ex
    exact no ⟨q,r,by omega⟩
  unfold ell
  rw [dite_eq_left ex,show Nat.find ex = k+1 by omega]

theorem firstError :
    WalkShort ten (pairs stem) 0 9 4 ∧ ell ten (pairs stem) 0 9 = 5 ∧
    ∃ P, PM ten Set.univ P := by
  have adj : ∀ a b, ten.Adj a b ↔ edge10 a b = true := fun _ _ => Iff.rfl
  refine ⟨⟨[1,2,3,4,2,1],(enumerate adj stemNear.pm.toValid).mp (by rw [tenWalks]; simp)⟩,?_⟩
  exact certify (k := 4) (p := [1,2,3,4,5,6,7,8]) adj stemNear
    (by rw [tenWalks]; simp) (by decide) (by decide)

def edge16 (a b : Fin 16) : Bool :=
  decide (a.val+1 = b.val ∨ b.val+1 = a.val ∨
    (a = 1 ∧ b = 13) ∨ (a = 13 ∧ b = 1) ∨ (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨
    (a = 12 ∧ b = 15) ∨ (a = 15 ∧ b = 12))

def sixteen : SimpleGraph (Fin 16) where
  Adj a b := edge16 a b
  symm := by constructor; intro a b; simp [edge16]; tauto
  loopless := by constructor; intro a; simp [edge16]; omega

def cycleA (i : Fin 16) : Fin 16 :=
  ([0,2,1,4,3,6,5,8,7,10,9,11,13,12,15,14] : List (Fin 16))[i.val]'i.isLt

def cycleB (i : Fin 16) : Fin 16 :=
  ([0,2,1,4,3,6,5,8,7,10,9,11,15,14,13,12] : List (Fin 16))[i.val]'i.isLt

theorem nearA : Near sixteen (pairs cycleA) 0 11 :=
  matching (by decide) (by decide) (by decide)
    (show ∀ i, cycleA i ≠ i → edge16 i (cycleA i) = true by decide)

theorem nearB : Near sixteen (pairs cycleB) 0 11 :=
  matching (by decide) (by decide) (by decide)
    (show ∀ i, cycleB i ≠ i → edge16 i (cycleB i) = true by decide)

theorem cycleWalks : walks edge16 cycleA 11 5 0 =
    [[1,2,3,4,2,1,13,12],[1,2,4,3,2,1,13,12]] ∧ walks edge16 cycleB 11 5 0 = [] := by decide

theorem exposable {v : Fin 16} (d : v ∈ D sixteen 11) : v.val < 12 ∧ v ≠ 1 := by
  obtain ⟨M,h⟩ := d
  by_cases z : v = 0
  · subst v; decide
  obtain ⟨j,e⟩ := (h.pm.covers 0).mpr ⟨Ne.symm z,by decide⟩
  have j1 : j = 1 := by
    have f : edge16 0 j = true := h.pm.edge e
    simp [edge16] at f
    omega
  subst j
  refine ⟨?_,(h.pm.ends e).2.1.symm⟩
  have cycle (a : Fin 16) (l : 12 ≤ a.val) (ne : a ≠ v) :
      ∃ b, M a b ∧ b ≠ v ∧ 12 ≤ b.val ∧ a.val % 2 ≠ b.val % 2 := by
    obtain ⟨b,r⟩ := (h.pm.covers a).mpr ⟨ne,by omega⟩
    have b1 : b ≠ 1 := fun t => (show a ≠ 0 by omega)
      (h.pm.uniq (t ▸ h.pm.sym r : M 1 a) (h.pm.sym e))
    have by' := (h.pm.ends r).2.2
    have f : edge16 a b = true := h.pm.edge r
    simp only [edge16,decide_eq_true_eq] at f
    exact ⟨_,r,(h.pm.ends r).2.1,by omega,by omega⟩
  by_contra! high
  have force (a c : Fin 16) (ha : 12 ≤ a.val) (hc : 12 ≤ c.val) (ac : a ≠ c)
      (la : a.val % 2 ≠ v.val % 2) (lc : c.val % 2 ≠ v.val % 2) : False := by
    obtain ⟨b,f,bv,hb,ab⟩ := cycle a ha (by omega)
    obtain ⟨d,g,dv,hd,cd⟩ := cycle c hc (by omega)
    have bd : b ≠ d := fun t => ac (h.pm.uniq (h.pm.sym f) (t ▸ h.pm.sym g : M b c))
    omega
  by_cases l : v.val % 2 = 0
  · exact force 13 15 (by decide) (by decide) (by decide) (by omega) (by omega)
  exact force 12 14 (by decide) (by decide) (by decide) (by omega) (by omega)

theorem coreBound {v : Fin 16} (s : v ∈ core sixteen 11) : v.val < 12 := by
  rcases s with (d|⟨vy,_,a,d,f⟩)|rfl
  · exact (exposable d).1
  · obtain ⟨l,z⟩ := exposable d
    have a11 : a ≠ 11 := by obtain ⟨_,h⟩ := d; exact h.ne
    change edge16 a v = true at f
    simp only [edge16,decide_eq_true_eq] at f
    omega
  decide

theorem sameCore :
    restrict (pairs cycleA) (core sixteen 11) = restrict (pairs cycleB) (core sixteen 11) := by
  have same : ∀ i : Fin 16, i.val < 12 → cycleA i = cycleB i := by decide
  funext i j
  apply propext
  by_cases h : i ∈ core sixteen 11
  · simp only [restrict,pairs,same _ (coreBound h)]
  simp [restrict,h]

theorem switchExample :
    WalkShort sixteen (pairs cycleA) 0 11 5 ∧ ¬ WalkShort sixteen (pairs cycleB) 0 11 5 ∧
    ell sixteen (pairs cycleA) 0 11 = 6 ∧ ell sixteen (pairs cycleB) 0 11 = 6 ∧
    ∃ P, PM sixteen Set.univ P := by
  have adj : ∀ a b, sixteen.Adj a b ↔ edge16 a b = true := fun _ _ => Iff.rfl
  have eq := equalCosts (M := pairs cycleA) (N := pairs cycleB) (G := sixteen)
    (H := sixteen) (x := 0) (y := 11) (fun p => by rw [samePaths nearA,sameCore,← samePaths nearB])
  obtain ⟨l,q⟩ := certify (k := 5) (p := [1,2,3,4,5,6,7,8,9,10]) adj nearA
    (by rw [cycleWalks.1]; simp) (by decide) (by decide)
  refine ⟨⟨[1,2,3,4,2,1,13,12],(enumerate adj nearA.pm.toValid).mp
    (by rw [cycleWalks.1]; simp)⟩,?_,l,eq.symm.trans l,q⟩
  rintro ⟨p,w,b⟩
  have t := (enumerate adj nearB.pm.toValid (k := 5)).mpr ⟨w,b⟩
  rw [cycleWalks.2] at t
  contradiction

end Examples
end Blossom
