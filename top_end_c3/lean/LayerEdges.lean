module
public import BrickGeometry

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {rank : V → ℕ} {cost : V → ℤ} {lo hi : ℕ → V} {i j r : ℕ}

theorem geoLayer (g : Geometry G X rank cost lo hi) (a : 1 ≤ i) (b : i ≤ 13) :
    Regular G X rank cost lo hi i := g.2.2 _ a b

theorem highAt (g : Geometry G X rank cost lo hi) (a : 1 ≤ i) (b : i ≤ 13) :
    hi i ∈ X ∧ rank (hi i) = i :=
  ⟨(geoLayer g a b).2.1,(geoLayer g a b).2.2.2.1⟩

theorem lowAt (g : Geometry G X rank cost lo hi) (a : 1 ≤ i) (b : i ≤ 13) :
    lo i ∈ X ∧ rank (lo i) = i :=
  ⟨(geoLayer g a b).1,(geoLayer g a b).2.2.1⟩

theorem geoCost (g : Geometry G X rank cost lo hi) (a : 1 ≤ rank x) (b : rank x ≤ 13) :
    cost x ≤ 1510 ∧ (x ≠ hi (rank x) → cost x ≤ 505) := by
  obtain ⟨_,_,_,_,_,l,h,_,u⟩ := geoLayer g a b
  have c := u x rfl
  rcases c with t|t
  · have := congrArg cost t
    omega
  have := congrArg cost t
  exact ⟨by omega,fun n => (n t).elim⟩

theorem gapBypass (g : Geometry G X rank cost lo hi) (p : ThreeConnected G X)
    (a : 5 ≤ i) (b : i ≤ 8) (u : x ∈ X) (v : y ∈ X)
    (s : 1 < rank x) (t : rank x < 13) (j : 1 < rank y) (k : rank y < 13) :
    ∃ z ∈ X, z ≠ x ∧ z ≠ y ∧ rank z ≤ i ∧
    ∃ w ∈ X, w ≠ x ∧ w ≠ y ∧ i < rank w ∧ adj G z w := by
  let T : Finset V := {x,y}
  have l := lowAt g (i := 1) le_rfl (by decide)
  have r := lowAt g (i := 13) (by decide) le_rfl
  have small : T.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have c := p.2 T (by simp [T,insert_subset_iff,u,v]) small
  have one : lo 1 ∈ X \ T := by
    refine mem_sdiff.mpr ⟨l.1,?_⟩
    simp only [T,mem_insert,mem_singleton]
    grind
  have last : lo 13 ∈ X \ T := by
    refine mem_sdiff.mpr ⟨r.1,?_⟩
    simp only [T,mem_insert,mem_singleton]
    grind
  let S := X.filter fun z => rank z ≤ i
  obtain ⟨z,h,d,w,f,n,e⟩ := leavesSet (U := S) c one
    (mem_filter.mpr ⟨l.1,by omega⟩) last (fun a => by have := (mem_filter.mp a).2; omega)
  simp only [mem_sdiff,T,mem_insert,mem_singleton,not_or] at h f
  exact ⟨_,h.1,h.2.1,h.2.2,(mem_filter.mp d).2,_,f.1,f.2.1,f.2.2,
    lt_of_not_ge fun t => n (mem_filter.mpr ⟨f.1,t⟩),e⟩

theorem seedLow (g : Geometry G X rank cost lo hi) (p : ThreeConnected G X) :
    ∃ i, 5 ≤ i ∧ i ≤ 9 ∧ cost (lo i) ≤ 20 := by
  have l := lowAt g (i := 7) (by decide) (by decide)
  have h := highAt g (i := 7) (by decide) (by decide)
  obtain ⟨u,a,ul,uh,ui,v,b,vl,vh,vi,e⟩ := gapBypass g p (i := 6) (by decide) (by decide)
    l.1 h.1 (by omega) (by omega) (by omega) (by omega)
  have j : 8 ≤ rank v := by
    by_contra! no
    have c := (geoLayer g (i := 7) (by decide) (by decide)).2.2.2.2.2.2.2.2 v (by omega)
    tauto
  have d := g.2.1 u v e
  have := g.1 u a
  have := g.1 v b
  obtain ⟨q,r⟩ := geoCost (x := u) g (by omega) (by omega)
  obtain ⟨s,t⟩ := geoCost (x := v) g (by omega) (by omega)
  have use (z) (f : 5 ≤ rank z) (k : rank z ≤ 9) (big : 990 ≤ cost z) :
      cost (lo (rank z)) ≤ 20 := by
    have w : z = hi (rank z) := by
      by_contra n
      have := (geoCost (x := z) g (by omega) (by omega)).2 n
      omega
    have := congrArg cost w
    have sum := (geoLayer g (i := rank z) (by omega) (by omega)).2.2.2.2.2.2.2.1
    omega
  by_cases z : 990 ≤ cost u
  · exact ⟨rank u,by omega,by omega,use u (by omega) (by omega) z⟩
  exact ⟨rank v,by omega,by omega,use v (by omega) (by omega) (by omega)⟩

theorem lowContacts (g : Geometry G X rank cost lo hi) (p : ThreeConnected G X)
    (a : 5 ≤ i) (b : i ≤ 9) (l : cost (lo i) ≤ 120) :
    adj G (lo i) (hi (i-1)) ∧ adj G (lo i) (hi (i+1)) := by
  obtain ⟨u,_,r,_,_,_,_,_,_⟩ := geoLayer g (i := i) (by omega) (by omega)
  have le := highAt g (i := i-1) (by omega) (by omega)
  have mid := highAt g (i := i) (by omega) (by omega)
  have ri := highAt g (i := i+1) (by omega) (by omega)
  have neq := (geoLayer g (i := i) (by omega) (by omega)).2.2.2.2.1.1
  have neighbors (y) (j : y ∈ X) (e : adj G (lo i) y) :
      y = hi (i-1) ∨ y = hi i ∨ y = hi (i+1) := by
    have := g.1 _ j
    have := g.2.1 _ _ e
    have := g.2.1 _ _ (adjSym e)
    obtain ⟨h,k⟩ := geoCost (x := y) g (by omega) (by omega)
    by_cases d : rank y = i
    · have c := (geoLayer g (i := i) (by omega) (by omega)).2.2.2.2.2.2.2.2 _ d
      exact .inr (.inl (c.resolve_left (Ne.symm e.1)))
    have z : y = hi (rank y) := by by_contra n; have := k n; omega
    have w : rank y = i-1 ∨ rank y = i+1 := by omega
    rcases w with w|w <;> rw [w] at z <;> tauto
  have force (j) (q : hi j ∈ X) (n : rank (hi j) ≠ i) :
      ∃ y, y ∈ X ∧ adj G (lo i) y ∧ y ≠ hi i ∧ y ≠ hi j := by
    have d : hi i ≠ hi j := by grind
    obtain ⟨y,k,t,e⟩ := avoidTwo p (by simp [insert_subset_iff,mid.1,q] : ({hi i,hi j} : Finset V) ⊆ X)
      (card_pair d).le u (by simp only [mem_insert,mem_singleton]; grind)
    simp at t
    exact ⟨_,k,e,t⟩
  obtain ⟨v,k,e,n,t⟩ := force (i+1) ri.1 (by omega)
  obtain ⟨w,j,f,o,s⟩ := force (i-1) le.1 (by omega)
  have left := (neighbors v k e).resolve_right (by tauto)
  have right := ((neighbors w j f).resolve_left s).resolve_left o
  exact ⟨left ▸ e,right ▸ f⟩

end C3
