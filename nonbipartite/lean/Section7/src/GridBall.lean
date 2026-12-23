module
public import GridEmbedding

@[expose] public section
noncomputable section
open Classical Finset
namespace Blossom.Grid

open Site
variable {m k : ℕ} {p : 0 < k} {a b : Site m k}

/-- A lower bound on the distance to y. -/
def depth : Site m k → ℕ
  | base _ => 0
  | arm _ _ h => h.val+1
  | cell _ _ _ => 2*k+1

theorem wireDepth (q : wire p a b) :
    depth a ≤ depth b+1 ∧ depth b ≤ depth a+1 := by
  cases a <;> cases b <;> simp only [depth,wire] at * <;> split at q <;> simp_all <;> omega

theorem frameDepth (q : Frame a b) :
    depth a ≤ depth b+1 ∧ depth b ≤ depth a+1 := by
  cases q <;> simp only [depth] <;> omega

theorem edgeDepth (q : (ambient m p).Adj a b) : depth b ≤ depth a+1 := by
  rcases q with (q|q)|q|q
  · exact (wireDepth q).2
  · exact (wireDepth q).1
  · exact (frameDepth q).2
  exact (frameDepth q).1

theorem depthBound {d : ℕ} (q : Within (ambient m p) (base 3) a d) : depth a ≤ d := by
  have aux (l : List (Site m k)) (u) (t : (u :: (l ++ [a])).IsChain (ambient m p).Adj) :
      depth a ≤ depth u + l.length + 1 := by
    induction l generalizing u with
    | nil => simpa using edgeDepth (p := p) (a := u) (b := a) (by simpa using t)
    | cons v l ih =>
      obtain ⟨e,t⟩ := List.isChain_cons_cons.mp t
      have := edgeDepth e
      have := ih v t
      simp only [List.length_cons]
      omega
  rcases q with rfl|⟨l,h,t⟩
  · simp [depth]
  have w := aux l _ h.chain
  simp only [depth,Nat.zero_add] at w
  exact w.trans t

theorem armPath (p : 0 < k) (s : Bool) (i : Fin m) (h : Fin (2*k)) :
    Within (ambient m p) (base 3) (arm s i h) (h.val+1) := by
  obtain ⟨h,t⟩ := h
  induction h with
  | zero =>
    exact Within.step (k := 0) (Or.inl rfl) (frameEdge (.start rfl))
  | succ h ih => exact (ih (by omega)).step (frameEdge (.step rfl))

def ball (m : ℕ) (p : 0 < k) := {v | Within (ambient m p) (base 3) v (2*k)}

theorem armInside (p : 0 < k) (s : Bool) (i : Fin m) (h : Fin (2*k)) :
    arm s i h ∈ ball m p := by
  rcases armPath p s i h with z|⟨l,t,d⟩
  · cases z
  exact Or.inr ⟨_,t,by omega⟩

theorem terminalDistance (p : 0 < k) (s : Bool) (i : Fin m) (d : ℕ) :
    Within (ambient m p) (base 3) (tip p s i) d ↔ 2*k ≤ d := by
  constructor
  · intro t
    have := depthBound t
    simp only [depth,tip] at this
    omega
  intro l
  rcases armInside p s i ⟨2*k-1,by omega⟩ with z|⟨_,h,d⟩
  · cases z
  exact Or.inr ⟨_,h,d.trans l⟩

theorem exterior (m : ℕ) (p : 0 < k) :
    C (ambient m p) (base 3) \ ball m p = K m k := by
  rw [Cbase]
  ext v
  constructor
  · rintro ⟨(⟨s,i,h,rfl⟩|t),l⟩
    · exact (l (armInside p s i h)).elim
    exact t
  rintro ⟨o,r,c,rfl⟩
  exact ⟨Or.inr ⟨_,_,_,rfl⟩,fun g => by
    have := depthBound g
    simp [depth] at this⟩

theorem gridBranch (p : 0 < k) (pos : 0 < m) : Branch (ambient m p) (K m k) := by
  let r0 : Fin (2*m) := ⟨0,by omega⟩
  let c0 : Fin m := ⟨0,pos⟩
  let root : Site m k := cell false r0 c0
  have mem (o r c) : (cell o r c : Site m k) ∈ K m k := ⟨_,_,_,rfl⟩
  refine ⟨⟨root,mem _ _ _⟩,?_⟩
  intro f flat
  have localEdge {r c u v} (e : wire p (cell true r c : Site m k) (cell false u v)) :
      f (cell true r c) ↔ f (cell false u v) :=
    flat _ (mem _ _ _) _ (mem _ _ _) (Or.inl (Or.inl e))
  have pair (r c) : f (cell true r c) ↔ f (cell false r c) :=
    localEdge (Or.inl ⟨rfl,rfl⟩)
  have zero (r : Fin (2*m)) : f root ↔ f (cell false r c0) := by
    obtain ⟨r,h⟩ := r
    induction r with
    | zero => rfl
    | succ r ih =>
      let u : Fin (2*m) := ⟨r,by omega⟩
      exact ((ih u.isLt).trans (pair u c0).symm).trans
        (localEdge (Or.inr (Or.inr ⟨rfl,rfl⟩)))
  have reach (r : Fin (2*m)) (c : Fin m) : f root ↔ f (cell false r c) := by
    obtain ⟨c,h⟩ := c
    induction c with
    | zero => exact zero r
    | succ c ih =>
      let u : Fin m := ⟨c,by omega⟩
      exact ((ih u.isLt).trans (pair r u).symm).trans
        (localEdge (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  have all (o r c) : f root ↔ f (cell o r c) := by
    cases o
    · exact reach _ _
    exact (reach _ _).trans (pair _ _).symm
  rintro _ ⟨_,_,_,rfl⟩ _ ⟨_,_,_,rfl⟩
  exact (all _ _ _).symm.trans (all _ _ _)

theorem touches (p : 0 < k) (s : Bool) (i : Fin m) :
    tip p s i ∈ ports (ambient m p) (ball m p) (K m k) := by
  have pos := i.isLt
  refine ⟨armInside _ _ _ _,?_⟩
  cases s
  · exact ⟨cell false ⟨i.val,by omega⟩ ⟨0,by omega⟩,⟨_,_,_,rfl⟩,
      Or.inl (Or.inl ⟨rfl,rfl,rfl⟩)⟩
  exact ⟨cell true ⟨m+i.val,by omega⟩ ⟨m-1,by omega⟩,⟨_,_,_,rfl⟩,
    Or.inl (Or.inr ⟨rfl,rfl,by simp; omega⟩)⟩

theorem boundary (m : ℕ) (p : 0 < k) :
    ports (ambient m p) (ball m p) (K m k) =
    ↑(pins p false (univ : Finset (Fin m)) ∪ pins p true univ) := by
  ext v
  constructor
  · rintro ⟨l,_,⟨o,r,c,rfl⟩,e⟩
    rcases e with e|e|e
    · cases v with
      | base => rcases e with e|e <;> cases o <;> simp [wire] at e
      | cell =>
        have := depthBound l
        simp [depth] at this
      | arm s i h =>
        have t : h.val = 2*k-1 := by
          rcases e with e|e <;> cases s <;> cases o <;> simp [wire] at e <;> tauto
        have eq : arm s i h = tip p s i := by unfold tip; congr 1; exact Fin.ext t
        rw [eq]
        have a : tip p s i ∈ pins p s univ := mem_image.mpr ⟨_,mem_univ _,rfl⟩
        cases s
        · exact mem_union_left _ a
        exact mem_union_right _ a
    · cases e
    cases e
  intro h
  rcases mem_union.mp h with t|t <;> obtain ⟨i,_,rfl⟩ := mem_image.mp t <;> exact touches _ _ _

theorem boundarySize (m : ℕ) (p : 0 < k) :
    (ports (ambient m p) (ball m p) (K m k)).toFinset.card = 2*m := by
  rw [boundary]
  simp only [Finset.toFinset_coe]
  rw [card_union_of_disjoint (pinDisjoint _ _ _),pinCard,pinCard]
  simp [two_mul]

theorem closedGrid (e : (ambient m p).Adj a b) (t : a ∈ K m k) (h : b ∉ ball m p) :
    b ∈ K m k := by
  obtain ⟨o,r,c,rfl⟩ := t
  cases b with
  | cell => exact ⟨_,_,_,rfl⟩
  | arm => exact (h (armInside _ _ _ _)).elim
  | base =>
    rcases e with (e|e)|e|e
    · cases o <;> simp [wire] at e
    · cases o <;> simp [wire] at e
    · cases e
    cases e

theorem actualComponent (p : 0 < k) (pos : 0 < m) :
    let P := components (ambient m p) (ball m p)
    ∃ i, piece P i = K m k := by
  intro P
  obtain ⟨⟨v,t⟩,conn⟩ := gridBranch p pos
  have outsideK {u} (s : u ∈ K m k) : u ∉ ball m p :=
    (show u ∈ C (ambient m p) (base 3) \ ball m p by rw [exterior]; exact s).2
  obtain ⟨i,hi⟩ : ∃ i, v ∈ piece P i := by
    cases h : P.owner v with
    | none => exact (outsideK t ((P.inner v).mp h)).elim
    | some i => exact ⟨i,h⟩
  refine ⟨i,?_⟩
  ext u
  constructor
  · intro q
    apply ((componentBranch i).2 (fun a => a ∈ K m k) ?_ v hi u q).mp t
    exact fun _ a _ b e => ⟨fun l => closedGrid e l (outside b),
      fun l => closedGrid e.symm l (outside a)⟩
  intro q
  apply (conn (fun a => a ∈ piece P i) ?_ v t u q).mp hi
  intro a ha b hb e
  change P.owner a = some i ↔ P.owner b = some i
  rw [P.separate e (outsideK ha) (outsideK hb)]

theorem triangle (p : 0 < k) (two : 2 ≤ m) :
    ∃ a b : Site m k, (ambient m p).Adj (base 3) a ∧ (ambient m p).Adj a b ∧
      (ambient m p).Adj b (base 3) := by
  let h : Fin (2*k) := ⟨0,by omega⟩
  exact ⟨arm false ⟨0,by omega⟩ h,arm false ⟨1,by omega⟩ h,frameEdge (.start rfl),
    frameEdge (.pair rfl rfl rfl),(frameEdge (.start rfl)).symm⟩

end Blossom.Grid
