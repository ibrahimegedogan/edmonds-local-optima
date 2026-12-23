module
public import BlossomMatching
public import Mathlib.Data.ENat.Basic

@[expose] public section
noncomputable section
open Classical Finset
namespace Blossom
variable {V : Type} {G : SimpleGraph V}

variable {M N : Reln V} {x y a b : V} {p : List V} {k : ℕ}

/-- Pairs consume the two edges x-a=b, then continue at b. -/
inductive Steps (G : SimpleGraph V) (M : Reln V) : V → List V → Prop
  | done {x : V} : Steps G M x []
  | step {x a b : V} {p : List V} : G.Adj x a → M a b → Steps G M b p → Steps G M x (a :: b :: p)

/-- With free ends, all odd edges are automatically unmatched (see alternating). -/
def Aug (G : SimpleGraph V) (M : Reln V) (x y : V) (p : List V) :=
  Path G x y p ∧ Steps G M x p

inductive Alternates (M : Reln V) (y : V) : V → List V → Prop
  | last {x : V} : ¬ M x y → Alternates M y x []
  | step {x a b : V} {p : List V} : ¬ M x a → M a b → Alternates M y b p → Alternates M y x (a :: b :: p)

theorem Path.tail (h : Path G x y (a :: b :: p)) : Path G b y p := by
  exact ⟨(List.nodup_cons.mp (List.nodup_cons.mp h.simple).2).2,
    (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp h.chain).2).2⟩

theorem alternating (v : Valid G M) (f : ∀ z, ¬ M z y) (r : Aug G M x y p) : Alternates M y x p := by
  obtain ⟨h,s⟩ := r
  induction s with
  | done => exact .last (f _)
  | @step x a b p g e _ ih =>
    have l : x ≠ b := fun eq => h.ends.2.1 (by simp [eq])
    exact .step (fun m => l (v.uniq (v.sym m) e)) e (ih h.tail)

theorem Steps.map {H : SimpleGraph V} (s : Steps G M x p)
    (g : ∀ i ∈ x :: p, ∀ j ∈ p, G.Adj i j → H.Adj i j)
    (m : ∀ i ∈ p, ∀ j ∈ p, M i j → N i j) : Steps H N x p := by
  induction s with
  | done => exact .done
  | step e f _ ih =>
    exact .step (g _ (by simp) _ (by simp) e) (m _ (by simp) _ (by simp) f)
      (ih (fun i hi j hj => g i (by simp only [List.mem_cons] at *; grind)
        j (by simp only [List.mem_cons] at *; grind))
        (fun i hi j hj => m i (by simp [hi]) j (by simp [hj])))

inductive Layers (G : SimpleGraph V) (y : V) : V → List V → Prop
  | done {x : V} : x ∈ D G y → Layers G y x []
  | step {x a b : V} {p : List V} : x ∈ D G y → a ∈ D G y ∪ A G y →
      Layers G y b p → Layers G y x (a :: b :: p)

/-- Every even prefix can be flipped, including the prefix ending at the last mate. -/
theorem evenPrefixes (h : Near G M x y) (s : Steps G M x p) (u : (x :: p).Nodup)
    (avoid : y ∉ p) : Layers G y x p := by
  induction p using List.twoStepInduction generalizing x M with
  | nil => exact .done h.exposed
  | singleton a => cases s
  | cons_cons a b p ih =>
     obtain ⟨g,e,t⟩ := (show G.Adj x a ∧ M a b ∧ Steps G M b p by cases s; exact ⟨by assumption,by assumption,by assumption⟩)
     have a0 : a ∉ p := fun i => (List.nodup_cons.mp (List.nodup_cons.mp u).2).1 (by simp [i])
     have next := h.move g e
     have w : Steps G (slide M x a) b p :=
       t.map (fun _ _ _ _ z => z) (fun i hi j hj z =>
         Or.inl ⟨z,fun l => a0 (l ▸ hi),fun l => a0 (l ▸ hj)⟩)
     have ac := (nextCore h.exposed g).resolve_right (h.pm.ends e).1.2
     exact .step h.exposed ac (ih next w (List.nodup_cons.mp (List.nodup_cons.mp u).2).2
       (fun l => avoid (by simp [l])))

theorem noLeak (h : Near G M x y) (r : Aug G M x y p) :
    ∀ i ∈ x :: (p ++ [y]), i ∈ core G y := by
  have z := evenPrefixes h r.2 (by
    have t : ((x :: p) ++ [y]).Nodup := r.1.simple
    exact t.of_append_left) r.1.ends.2.2
  clear h r
  induction z with
  | done d =>
    intro i hi; simp only [List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl
    · exact Or.inl (Or.inl d)
    exact Or.inr rfl
  | step d a _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact Or.inl (Or.inl d)
    rcases List.mem_cons.mp hi with rfl|hi
    · exact Or.inl a
    exact ih _ hi

def inside (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ i ∈ S ∧ j ∈ S
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

theorem chainInside {S : Set V} (h : p.IsChain G.Adj) (sub : ∀ i ∈ p, i ∈ S) :
    p.IsChain (inside G S).Adj := by
  induction p using List.twoStepInduction with
  | nil => exact .nil
  | singleton => exact .singleton _
  | cons_cons a b t _ ih =>
    obtain ⟨g,r⟩ := List.isChain_cons_cons.mp h
    exact .cons_cons ⟨g,sub _ (by simp),sub _ (by simp)⟩
      (ih b r (fun i hi => sub i (List.mem_cons_of_mem _ hi)))

theorem pathInside {S : Set V} (r : Aug G M x y p)
    (sub : ∀ i ∈ x :: (p ++ [y]), i ∈ S) :
    Aug (inside G S) (restrict M S) x y p := by
  have l : ∀ i ∈ p, i ∈ S := fun i hi => sub i (by simp [hi])
  have u : ∀ i ∈ x :: p, i ∈ S := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact sub _ (by simp)
    exact l _ hi
  exact ⟨⟨r.1.simple,chainInside r.1.chain sub⟩,r.2.map
    (fun i hi j hj e => ⟨e,u _ hi,l _ hj⟩) (fun i hi j hj e => ⟨e,l _ hi,l _ hj⟩)⟩

theorem liftPath {S : Set V} (r : Aug (inside G S) (restrict M S) x y p) :
    Aug G M x y p :=
  ⟨⟨r.1.simple,r.1.chain.imp (fun _ _ e => e.1)⟩,
    r.2.map (fun _ _ _ _ e => e.1) (fun _ _ _ _ e => e.1)⟩

theorem samePaths (h : Near G M x y) :
    Aug G M x y p ↔ Aug (inside G (core G y)) (restrict M (core G y)) x y p :=
  ⟨fun r => pathInside r (noLeak h r),liftPath⟩

def Short (G : SimpleGraph V) (M : Reln V) (x y : V) (k : ℕ) :=
  ∃ p, Aug G M x y p ∧ p.length + 1 ≤ 2*k-1

def ell (G : SimpleGraph V) (M : Reln V) (x y : V) : ℕ∞ :=
  if h : ∃ k, Short G M x y k then ↑(Nat.find h) else ⊤

theorem ell_le : ell G M x y ≤ ↑k ↔ Short G M x y k := by
  unfold ell
  split
  next h =>
    rw [ENat.natCast_le_natCast]
    refine ⟨?_,Nat.find_min' h⟩
    intro l
    obtain ⟨p,r,t⟩ := Nat.find_spec h
    exact ⟨p,r,by omega⟩
  next h => exact iff_of_false (ENat.natCast_lt_top _).not_ge (fun s => h ⟨_,s⟩)

theorem equalCosts {H : SimpleGraph V} (h : ∀ p, Aug G M x y p ↔ Aug H N x y p) :
    ell G M x y = ell H N x y := by
  have e : Short G M x y = Short H N x y := by
    funext d; simp only [Short,h]
  unfold ell
  rw [e]

theorem restriction [Fintype V] (h : Near G M x y) :
    PM G (except x y ∩ core G y) (restrict M (core G y)) ∧
    ell G M x y = ell (inside G (core G y)) (restrict M (core G y)) x y :=
  ⟨h.pm.piece (fun _ _ => coreClosed h),equalCosts (fun _ => samePaths h)⟩

theorem extension (d : x ∈ D G y) (m : PM G (except x y ∩ core G y) M)
    (n : PM G (C G y) N) :
    Near G (join M N) x y ∧ restrict (join M N) (core G y) = M ∧
    ell G (join M N) x y = ell (inside G (core G y)) M x y := by
  have dx : x ∈ core G y := Or.inl (Or.inl d)
  have dy : y ∈ core G y := Or.inr rfl
  obtain ⟨_,q⟩ := d
  have eq : (except x y ∩ core G y) ∪ C G y = except x y := by
    ext i; simp only [Set.mem_union,C,Set.mem_compl_iff,except,Set.mem_ofPred_eq]
    grind
  have v := m.combine n (Set.disjoint_left.mpr (fun _ l r => r l.2))
  rw [eq] at v
  have a : Near G (join M N) x y := ⟨q.ne,v⟩
  have e : restrict (join M N) (core G y) = M := by
    funext i j; apply propext
    exact ⟨fun l => l.1.resolve_right (fun b => (n.ends b).1 l.2.1),
      fun l => ⟨Or.inl l,(m.ends l).1.2,(m.ends l).2.2⟩⟩
  exact ⟨a,e,equalCosts (fun _ => by rw [samePaths a,e])⟩

theorem attainable [Fintype V] (d : x ∈ D G y) (z : ℕ∞) :
    (∃ M, Near G M x y ∧ ell G M x y = z) ↔
    ∃ M, PM G (except x y ∩ core G y) M ∧ ell (inside G (core G y)) M x y = z := by
  constructor
  · rintro ⟨M,h,rfl⟩
    exact ⟨_,(restriction h).1,(restriction h).2.symm⟩
  rintro ⟨M,h,rfl⟩
  obtain ⟨_,r⟩ := d
  have e := extension r.exposed h (outsidePM r)
  exact ⟨_,e.1,e.2.2⟩

end Blossom
