module
public import Intervals

@[expose] public section
noncomputable section
open Classical Finset
namespace TopEnd
namespace Line
variable {G F M : Edges ℕ} {s t n x y i j k l : ℕ} {D E : ℕ → ℕ → Prop}

def hole (F : Edges ℕ) (x : ℕ) :=
  ∃ a b, a+1 < b ∧ ({a,b} : Finset ℕ) ∈ F ∧ (x=a ∨ x=b)

theorem consecutive (m : Match G F) (p : ({x,x+1} : Finset ℕ) ∈ F) :
    ¬hole F x ∧ ¬hole F (x+1) := by
  constructor <;> rintro ⟨a,b,l,e,w⟩ <;>
    have := clash m p e (by omega) (by omega) (by omega) <;> omega

/-- A run with no endpoints of long edges must pair off starting from the left. -/
theorem runPairs (m : Match (graph n D) F) (h : 2*F.card=n)
    (z : k=0 ∨ hole F (k-1)) (r : l ≤ n)
    (free : ∀ x, k ≤ x → x < l → ¬hole F x) (a : k ≤ i) (b : i < l) (e : i%2=k%2) :
    ({i,i+1} : Finset ℕ) ∈ F := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨u,v,uv,_,_,f,t⟩ := incident m h (x:=i) (by omega)
    have adj : v=u+1 := by
      by_contra bad
      exact free i a b ⟨u,v,by omega,f,t⟩
    subst v
    rcases t with rfl|rfl
    · exact f
    by_cases eq : u+1=k
    · exact ((consecutive m f).1 (by rw [show u=k-1 by omega]; exact z.resolve_left (by omega))).elim
    have j := ih (u-1) (by omega) (by omega) (by omega) (by omega)
    have := clash m j f (by omega) (by omega) (by omega)
    omega

theorem gapParity (m : Match (graph n D) F) (h : 2*F.card=n)
    (a : k ≤ l) (z : k=0 ∨ hole F (k-1)) (r : l ≤ n) (w : l=n ∨ hole F l)
    (free : ∀ x, k ≤ x → x < l → ¬hole F x) : k%2 = l%2 := by
  by_contra ne
  have e := runPairs m h z r free (i:=l-1) (by omega) (by omega) (by omega)
  rw [show l-1+1=l by omega] at e
  rcases w with eq|w
  · subst l
    have := mem_range.mp (graphBound _ _ (memV.mpr
      ⟨_,m.sub e,(by simp : n ∈ ({n-1,n} : Finset ℕ))⟩))
    omega
  exact (consecutive m (x:=l-1) (by rwa [show l-1+1=l by omega])).2
    (by rwa [show l-1+1=l by omega])

theorem rigid (m : MaxM (graph (2*n) D) F) (h : nu (graph (2*n) D)=n)
    (free : ∀ x, ¬hole F x) : F=graph (2*n) even := by
  symm
  apply eq_of_subset_of_card_le
  · intro e q
    obtain ⟨x,y,l,r,⟨i,t⟩,rfl⟩ := graphMem.mp q
    subst y
    exact runPairs m.toMatch (by rw [m.size,h]) (k:=0) (.inl rfl) le_rfl
      (fun x _ _ => free x) (by omega) (by omega) t
  obtain ⟨q,t⟩ := diagonal (n:=n) (D:=even) (fun _ _ _ _ a => a)
  rw [m.size,h,q.size,t]

theorem disjointShifts (n : ℕ) : Disjoint (graph n even) (graph n odd) := by
  apply disjoint_left.mpr
  intro e h j
  obtain ⟨x,y,l,r,⟨_,i⟩,rfl⟩ := graphMem.mp h
  have := ((pairMem l r).mp j).2
  omega

/-- Specialize the overlap maximum to natural vertices, identifying the
    two decision procedures for equality by proof irrelevance. -/
theorem lineMaximum (G M : Edges ℕ) :
    ∃ F, MaxM G F ∧ (F ∩ M).card = best G (nu G) M := by
  obtain ⟨F,f,e⟩ := maximumOverlap G M
  refine ⟨F,f,?_⟩
  rw [← e]
  congr 3
  exact Subsingleton.elim _ _

theorem lineLower (m : MaxM G F) (M : Edges ℕ) :
    (F ∩ M).card ≤ best G (nu G) M := by
  refine le_trans (le_of_eq ?_) (bestGe m.toMatch m.size M)
  congr 3
  exact Subsingleton.elim _ _

end Line
end TopEnd
