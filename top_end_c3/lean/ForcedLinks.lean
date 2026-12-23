module
public import LayerEdges

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {rank : V → ℕ} {cost : V → ℤ} {lo hi : ℕ → V} {i j r : ℕ}

theorem propagateLow (g : Geometry G X rank cost lo hi) (p : ThreeConnected G X)
    (a : 5 ≤ i) (b : i ≤ 9) : cost (lo i) ≤ 104 := by
  obtain ⟨r,h,k,n⟩ := seedLow g p
  have step (j t) (u : 5 ≤ j) (v : j ≤ 9) (s : 5 ≤ t) (w : t ≤ 9)
      (l : cost (lo j) ≤ 120) (z : t+1 = j ∨ j+1 = t) : cost (lo t) ≤ cost (lo j)+21 := by
    have e : adj G (lo j) (hi t) := by
      have q := lowContacts g p u v l
      rcases z with z|z
      · rw [show t = j-1 by omega]
        exact q.1
      rw [← z]
      exact q.2
    have r := (lowAt g (i := j) (by omega) (by omega)).2
    have d := (highAt g (i := t) (by omega) (by omega)).2
    have sum := (geoLayer g (i := t) (by omega) (by omega)).2.2.2.2.2.2.2.1
    have := g.2.1 _ _ e
    have := g.2.1 _ _ (adjSym e)
    omega
  have path (m : ℕ) (l : m ≤ 4) (j) (u : 5 ≤ j) (v : j ≤ 9)
      (s : r ≤ j+m) (t : j ≤ r+m) : cost (lo j) ≤ 20+21*(m : ℤ) := by
    induction m generalizing j with
    | zero =>
      rw [show j = r by omega]
      omega
    | succ m ih =>
      rcases lt_trichotomy j r with d|d|d
      · have z := ih (by omega) (j+1) (by omega) (by omega) (by omega) (by omega)
        have := step (j+1) j (by omega) (by omega) u v (by omega) (by omega)
        omega
      · rw [d]; omega
      have z := ih (by omega) (j-1) (by omega) (by omega) (by omega) (by omega)
      have := step (j-1) j (by omega) (by omega) u v (by omega) (by omega)
      omega
  exact (path 4 le_rfl i a b (by omega) (by omega)).trans (by decide)

theorem forceSpan (g : Geometry G X rank cost lo hi) (p : ThreeConnected G X)
    (a : 6 ≤ i) (b : i ≤ 7) : adj G (hi (i-1)) (hi (i+2)) := by
  have h := highAt g (i := i) (by omega) (by omega)
  have k := highAt g (i := i+1) (by omega) (by omega)
  obtain ⟨u,x,l,_,s,v,y,_,r,t,e⟩ := gapBypass g p (i := i) (by omega) (by omega)
    h.1 k.1 (by omega) (by omega) (by omega) (by omega)
  have d := g.2.1 _ _ e
  have := g.1 _ x
  have := g.1 _ y
  obtain ⟨f,q⟩ := geoCost (x := u) g (by omega) (by omega)
  obtain ⟨m,n⟩ := geoCost (x := v) g (by omega) (by omega)
  have left : rank u < i := by
    by_contra! z
    have eq := ((geoLayer g (i := i) (by omega) (by omega)).2.2.2.2.2.2.2.2 u
      (by omega)).resolve_right l
    have := congrArg cost eq
    have := propagateLow g p (i := i) (by omega) (by omega)
    have c : rank v = i+1 := by omega
    rw [c] at n
    have := n r
    omega
  have right : i+1 < rank v := by
    by_contra! z
    have eq := ((geoLayer g (i := i+1) (by omega) (by omega)).2.2.2.2.2.2.2.2 v
      (by omega)).resolve_right r
    have := congrArg cost eq
    have := propagateLow g p (i := i+1) (by omega) (by omega)
    omega
  have u1 : u = hi (rank u) := by by_contra bad; have := q bad; omega
  have v1 : v = hi (rank v) := by by_contra bad; have := n bad; omega
  rw [show rank u = i-1 by omega] at u1
  rw [show rank v = i+2 by omega] at v1
  rwa [u1,v1] at e

end C3
