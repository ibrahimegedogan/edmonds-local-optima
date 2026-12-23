module
public import PlanarContact
public import NoLeak

@[expose] public section
noncomputable section
open Classical Finset
namespace Blossom
variable {V : Type} {G : SimpleGraph V}

variable {M N : Reln V} {x y i : V} {p : List V} {d k : ℕ} {S K : Set V}

/-- Vertices on a simple odd path of at most d edges, with both ends always included. -/
def shortCore (G : SimpleGraph V) (x y : V) (d : ℕ) : Set V :=
  {v | v = x ∨ v = y ∨ ∃ p, Path G x y p ∧ p.length % 2 = 0 ∧ p.length+1 ≤ d ∧ v ∈ p}

def ports (G : SimpleGraph V) (S K : Set V) :=
  {v | v ∈ S ∧ ∃ z ∈ K, G.Adj v z}

theorem wholeRoute (r : Path G x y p) (even : p.length % 2 = 0) (l : p.length+1 ≤ d) :
    Route G (shortCore G x y d) x y d p :=
  ⟨r,Or.inl rfl,Or.inr (Or.inl rfl),fun _ h => Or.inr (Or.inr ⟨p,r,even,l,h⟩),l⟩

/-- Equivalent to the existence of an undirected path of length at most d. -/
def Within (G : SimpleGraph V) (x v : V) (d : ℕ) :=
  x = v ∨ ∃ p, Path G x v p ∧ p.length+1 ≤ d

theorem shortRadius (ne : ∃ p, Path G x y p ∧ p.length % 2 = 0 ∧ p.length+1 ≤ d)
    (u : i ∈ shortCore G x y d) : Within (inside G (shortCore G x y d)) x i d := by
  have sub {p : List V} (h : Path G x y p) (e : p.length % 2 = 0) (l : p.length+1 ≤ d) :
      Path (inside G (shortCore G x y d)) x y p := by
    refine ⟨h.simple,chainInside h.chain ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|t
    · exact Or.inl rfl
    rcases List.mem_append.mp t with t|t
    · exact (wholeRoute h e l).sub _ t
    exact Or.inr (Or.inl (by simpa using t))
  rcases u with rfl|rfl|⟨p,h,e,l,a⟩
  · exact Or.inl rfl
  · obtain ⟨_,h,e,l⟩ := ne
    exact Or.inr ⟨_,sub h e l,l⟩
  obtain ⟨p,q,rfl⟩ := List.append_of_mem a
  refine Or.inr ⟨_,(sub h e l).cut.1,?_⟩
  simp only [List.length_append,List.length_cons] at l
  omega

theorem exteriorBound [Fintype V] (free : ¬ Minor33 G) (connected : Branch G K)
    (sep : Disjoint (shortCore G x y d) K) :
    (ports G (shortCore G x y d) K).toFinset.card ≤ 2 + F d := by
  let S := shortCore G x y d
  let T := ports G S K
  have h := contactBound free sep connected (T := T) (fun _ m => m.2) d x y
  have sub : T.toFinset ⊆ ({x,y} : Finset V) ∪ contacts G S T x y d := by
    intro i hi
    have t := Set.mem_toFinset.mp hi
    rcases t.1 with q|q|⟨p,r,e,l,m⟩
    · exact mem_union_left _ (by simp [q])
    · exact mem_union_left _ (by simp [q])
    exact mem_union_right _ (contact.mpr ⟨t,p,wholeRoute r e l,m⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_le_two h))

theorem Steps.even (s : Steps G M x p) : p.length % 2 = 0 := by
  induction s with
  | done => rfl
  | step _ _ _ ih => simp only [List.length_cons]; omega

theorem shortPaths (l : p.length+1 ≤ d) :
    Aug G M x y p ↔ Aug (inside G (shortCore G x y d)) (restrict M (shortCore G x y d)) x y p := by
  refine ⟨fun r => pathInside r ?_,liftPath⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl|m
  · exact Or.inl rfl
  rcases List.mem_append.mp m with m|m
  · exact (wholeRoute r.1 r.2.even l).sub _ m
  exact Or.inr (Or.inl (by simpa using m))

theorem shortTest (x y : V) (k : ℕ) (M : Reln V) (G : SimpleGraph V) :
    let S := shortCore G x y (2*k-1)
    Short G M x y k ↔ Short (inside G S) (restrict M S) x y k := by
  exact ⟨fun ⟨p,r,b⟩ => ⟨p,(shortPaths b).mp r,b⟩,fun ⟨p,r,b⟩ => ⟨p,liftPath r,b⟩⟩

end Blossom
