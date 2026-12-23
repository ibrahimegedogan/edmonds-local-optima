module
public import SimpleRoutes

@[expose] public section
noncomputable section
open Classical Finset
namespace Blossom
variable {V : Type} {G : SimpleGraph V}

/-- Connectedness via cuts. Every two-colouring constant along internal
    edges is constant on the nonempty branch set. -/
def Branch (G : SimpleGraph V) (S : Set V) :=
  S.Nonempty ∧ ∀ f : V → Prop, (∀ i ∈ S, ∀ j ∈ S, G.Adj i j → (f i ↔ f j)) →
    ∀ i ∈ S, ∀ j ∈ S, f i ↔ f j

def Touch (G : SimpleGraph V) (S T : Set V) := ∃ i ∈ S, ∃ j ∈ T, G.Adj i j

def Triple (G : SimpleGraph V) (S T U : Set V) :=
  Branch G S ∧ Branch G T ∧ Branch G U ∧ Disjoint S T ∧ Disjoint S U ∧ Disjoint T U

def Across (G : SimpleGraph V) (S X Y Z : Set V) :=
  Disjoint S X ∧ Disjoint S Y ∧ Disjoint S Z ∧ Touch G S X ∧ Touch G S Y ∧ Touch G S Z

/-- Standard branch-set model. Extra edges are allowed. -/
def Minor33 (G : SimpleGraph V) :=
  ∃ A B C X Y Z : Set V, Triple G A B C ∧ Triple G X Y Z ∧
    Across G X A B C ∧ Across G Y A B C ∧ Across G Z A B C

variable {a b c : V} {p q r : List V} {S T K : Set V} {d : ℕ}

theorem singleBranch (G : SimpleGraph V) (a : V) : Branch G {a} := by
  refine ⟨⟨a,rfl⟩,?_⟩
  simp

def interior (p : List V) : Set V := {v | v ∈ p}

theorem chainConst (f : V → Prop) (flat : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → (f i ↔ f j))
    (h : (a :: p).IsChain G.Adj) (sub : ∀ v ∈ a :: p, v ∈ S) :
    ∀ i ∈ a :: p, f a ↔ f i := by
  induction p generalizing a with
  | nil => simp
  | cons b p ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · rfl
    obtain ⟨e,t⟩ := List.isChain_cons_cons.mp h
    exact (flat _ (sub _ (by simp)) _ (sub _ (by simp)) e).trans
      (ih t (fun v hv => sub _ (List.mem_cons_of_mem _ hv)) i hi)

theorem interiorBranch (h : Path G a b p) (ne : p ≠ []) : Branch G (interior p) := by
  have all : ((a :: p) ++ [b]).IsChain G.Adj := h.chain
  have t : p.IsChain G.Adj := (List.IsChain.left_of_append all).tail
  cases p with
  | nil => contradiction
  | cons c p =>
    refine ⟨⟨c,List.mem_cons_self⟩,?_⟩
    intro f flat i hi j hj
    have l := chainConst f flat t (fun _ e => e)
    exact (l _ hi).symm.trans (l _ hj)

structure Route (G : SimpleGraph V) (S : Set V) (a b : V) (d : ℕ) (p : List V) : Prop where
  path : Path G a b p
  left : a ∈ S
  right : b ∈ S
  sub : ∀ i ∈ p, i ∈ S
  len : p.length+1 ≤ d

def Marked (G : SimpleGraph V) (S T : Set V) (a b : V) (d : ℕ) (p : List V) :=
  Route G S a b d p ∧ ∃ i ∈ p, i ∈ T

def Attached (G : SimpleGraph V) (T K : Set V) := ∀ i ∈ T, ∃ z ∈ K, G.Adj i z

theorem branches (h : Marked G S T a b d p) (sep : Disjoint S K) (atK : Attached G T K) :
    Branch G (interior p) ∧ Across G (interior p) {a} {b} K := by
  obtain ⟨l,u,hu,t⟩ := h
  have ne : p ≠ [] := by rintro rfl; simp at hu
  obtain ⟨i,hi,e⟩ := l.path.first ne
  obtain ⟨j,hj,f⟩ := l.path.last ne
  obtain ⟨z,hz,g⟩ := atK _ t
  exact ⟨interiorBranch l.path ne,Set.disjoint_singleton_right.mpr l.path.ends.2.1,
    Set.disjoint_singleton_right.mpr l.path.ends.2.2,
    Set.disjoint_left.mpr (fun _ m => Set.disjoint_left.mp sep (l.sub _ m)),
    ⟨i,hi,a,rfl,e.symm⟩,⟨j,hj,b,rfl,f.symm⟩,u,hu,z,hz,g⟩

theorem threePaths (sep : Disjoint S K) (connected : Branch G K) (atK : Attached G T K)
    (hp : Marked G S T a b d p) (hq : Marked G S T a b d q) (hr : Marked G S T a b d r)
    (pq : Disjoint (interior p) (interior q)) (pr : Disjoint (interior p) (interior r))
    (qr : Disjoint (interior q) (interior r)) : Minor33 G := by
  obtain ⟨u,u'⟩ := branches hp sep atK
  obtain ⟨v,v'⟩ := branches hq sep atK
  obtain ⟨w,w'⟩ := branches hr sep atK
  exact ⟨{a},{b},K,_,_,_,⟨singleBranch _ _,singleBranch _ _,connected,
    Set.disjoint_singleton_left.mpr hp.1.path.ends.1,
    Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp sep hp.1.left),
    Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp sep hp.1.right)⟩,
    ⟨u,v,w,pq,pr,qr⟩,u',v',w'⟩

/-- The union of at most two interiors hits every marked route. -/
theorem blocker (free : ¬ Minor33 G) (sep : Disjoint S K) (connected : Branch G K)
    (atK : Attached G T K) (a b : V) (d : ℕ) :
    ∃ W : Finset V, W.card ≤ 2*d ∧
      ∀ r, Marked G S T a b (d+1) r → ∃ i ∈ r, i ∈ W := by
  by_cases e : ∃ p, Marked G S T a b (d+1) p
  · obtain ⟨p,hp⟩ := e
    have cp := p.toFinset_card_le.trans (Nat.le_of_succ_le_succ hp.1.len)
    by_cases f : ∃ q, Marked G S T a b (d+1) q ∧ Disjoint (interior p) (interior q)
    · obtain ⟨q,hq,dj⟩ := f
      have cq := q.toFinset_card_le.trans (Nat.le_of_succ_le_succ hq.1.len)
      refine ⟨p.toFinset ∪ q.toFinset,(card_union_le _ _).trans (by omega),?_⟩
      intro r hr
      by_contra! no
      exact free (threePaths sep connected atK hp hq hr dj
        (Set.disjoint_left.mpr fun i hi t => no i t (mem_union_left _ (List.mem_toFinset.mpr hi)))
        (Set.disjoint_left.mpr fun i hi t => no i t (mem_union_right _ (List.mem_toFinset.mpr hi))))
    refine ⟨p.toFinset,by omega,?_⟩
    intro r hr
    by_contra! no
    exact f ⟨r,hr,Set.disjoint_left.mpr fun i hi t => no i t (List.mem_toFinset.mpr hi)⟩
  exact ⟨∅,by simp,fun r hr => (e ⟨r,hr⟩).elim⟩

theorem Route.turn (h : Route G S a b d p) : Route G S b a d p.reverse :=
  ⟨h.path.turn,h.right,h.left,by simpa using h.sub,by simpa using h.len⟩

theorem Route.split (h : Route G S a b (d+1) (p ++ c :: q)) :
    Route G S a c d p ∧ Route G S c b d q := by
  have l := h.len
  simp only [List.length_append,List.length_cons] at l
  have hc := h.sub c (by simp)
  exact ⟨⟨h.path.cut.1,h.left,hc,fun i hi => h.sub i (by simp [hi]),by omega⟩,
    ⟨h.path.cut.2,hc,h.right,fun i hi => h.sub i (by simp [hi]),by omega⟩⟩

end Blossom
