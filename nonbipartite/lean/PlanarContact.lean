module
public import MinorContacts

@[expose] public section
noncomputable section
open Classical Finset
namespace Blossom
variable {V : Type} {G : SimpleGraph V}

/-- Edge-length parameter. At zero and one there are no interior vertices. -/
def F : ℕ → ℕ
  | 0 => 0
  | d+1 => 2*d + (2*(d+1)).choose 2 * F d

theorem F_one : F 1 = 0 := by simp [F]

variable [Fintype V] {S T K : Set V} {a b i : V} {d : ℕ}

def contacts (G : SimpleGraph V) (S T : Set V) (a b : V) (d : ℕ) :=
  univ.filter fun i => i ∈ T ∧ ∃ p, Route G S a b d p ∧ i ∈ p

theorem contact : i ∈ contacts G S T a b d ↔ i ∈ T ∧ ∃ p, Route G S a b d p ∧ i ∈ p := by
  simp [contacts]

theorem turnContact (h : i ∈ contacts G S T a b d) : i ∈ contacts G S T b a d := by
  obtain ⟨t,p,r,l⟩ := contact.mp h
  exact contact.mpr ⟨t,_,r.turn,by simpa using l⟩

/-- Index recursive instances by unordered pairs of cut vertices. -/
def pairContacts (G : SimpleGraph V) (S T : Set V) (d : ℕ) (P : Finset V) :=
  univ.filter fun i => ∃ u v, {u,v} = P ∧ i ∈ contacts G S T u v d

theorem pairBound (h : ∀ u v, (contacts G S T u v d).card ≤ F d)
    (P : Finset V) (sz : P.card = 2) : (pairContacts G S T d P).card ≤ F d := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp sz
  refine (card_le_card ?_).trans (h x y)
  intro i hi
  obtain ⟨u,v,e,t⟩ := (mem_filter.mp hi).2
  have l : x ∈ ({u,v} : Finset V) := by rw [e]; simp
  have r : y ∈ ({u,v} : Finset V) := by rw [e]; simp
  simp only [mem_insert,mem_singleton] at l r
  rcases l with rfl|rfl <;> rcases r with rfl|rfl
  · contradiction
  · exact t
  · exact turnContact t
  contradiction

theorem reduceContact {W : Finset V}
    (hit : ∀ p, Marked G S T a b (d+1) p → ∃ i ∈ p, i ∈ W) :
    contacts G S T a b (d+1) ⊆ W ∪
      ((insert a (insert b W)).powersetCard 2).biUnion (pairContacts G S T d) := by
  intro i hi
  by_cases l : i ∈ W
  · exact mem_union_left _ l
  obtain ⟨t,p,r,ip⟩ := contact.mp hi
  obtain ⟨c,hc,w⟩ := hit p ⟨r,i,ip,t⟩
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hc
  obtain ⟨r₁,r₂⟩ := r.split
  have add {s z : V} (s0 : s ∈ insert a (insert b W)) (z0 : z ∈ insert a (insert b W))
      {q : List V} (m : Route G S s z d q) (iq : i ∈ q) :
      i ∈ ((insert a (insert b W)).powersetCard 2).biUnion (pairContacts G S T d) := by
    refine mem_biUnion.mpr ⟨{s,z},mem_powersetCard.mpr ⟨?_,by simp [m.path.ends.1]⟩,?_⟩
    · exact insert_subset s0 (singleton_subset_iff.mpr z0)
    exact mem_filter.mpr ⟨mem_univ _,s,z,rfl,contact.mpr ⟨t,q,m,iq⟩⟩
  apply mem_union_right
  have cw : c ∈ insert a (insert b W) := by simp [w]
  rcases List.mem_append.mp ip with e|e
  · exact add (by simp) cw r₁ e
  exact add cw (by simp) r₂ ((List.mem_cons.mp e).resolve_left (fun eq => l (eq ▸ w)))

/-- Marked internal vertices on all short simple paths. K can be an entire
    connected exterior component. The exclusion is in the ambient graph. -/
theorem contactBound (free : ¬ Minor33 G) (sep : Disjoint S K) (connected : Branch G K)
    (atK : Attached G T K) (d : ℕ) (a b : V) :
    (contacts G S T a b d).card ≤ F d := by
  induction d generalizing a b with
  | zero =>
    have e : contacts G S T a b 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨_,_,r,_⟩ := contact.mp hi
      have := r.len
      omega
    simp [e]
  | succ d ih =>
    obtain ⟨W,w,h⟩ := blocker free sep connected atK a b d
    let B := insert a (insert b W)
    have lim : B.card ≤ 2*(d+1) := by
      have l := card_insert_le b W
      exact (card_insert_le _ _).trans (by omega)
    have q := card_biUnion_le_card_mul (B.powersetCard 2) (pairContacts G S T d) (F d)
      (fun P hp => pairBound ih P (mem_powersetCard.mp hp).2)
    rw [card_powersetCard] at q
    rw [F]
    exact (card_le_card (reduceContact h)).trans ((card_union_le _ _).trans
      (Nat.add_le_add w (q.trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 lim)))))

theorem apexContact (free : ¬ Minor33 G) {z : V} (outside : z ∉ S)
    (adj : ∀ i ∈ T, G.Adj i z) (d : ℕ) (a b : V) :
    (contacts G S T a b d).card ≤ F d :=
  contactBound free (Set.disjoint_singleton_right.mpr outside) (singleBranch G z)
    (fun i h => ⟨z,rfl,adj i h⟩) d a b

end Blossom
