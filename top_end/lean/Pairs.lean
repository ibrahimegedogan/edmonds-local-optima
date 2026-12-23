module
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
noncomputable section
open Classical Finset
namespace TopEnd

abbrev Edges (V : Type) := Finset (Finset V)
variable {V : Type} {G M F A B U : Edges V} {e f : Finset V} {x y : V} {n r c : ℕ}

def verts (M : Edges V) := M.biUnion id

theorem memV : x ∈ verts M ↔ ∃ e ∈ M, x ∈ e := by simp [verts]

theorem vmono (h : M ⊆ F) : verts M ⊆ verts F := by
  intro a ha
  obtain ⟨e,l,t⟩ := memV.mp ha
  exact memV.mpr ⟨e,h l,t⟩

structure Match (G M : Edges V) : Prop where
  sub : M ⊆ G
  two : ∀ e ∈ M, e.card = 2
  uniq : ∀ ⦃e f x⦄, e ∈ M → f ∈ M → x ∈ e → x ∈ f → e = f

theorem blank (G : Edges V) : Match G ∅ := by constructor <;> simp

theorem Match.part (h : Match G M) (l : A ⊆ M) : Match G A :=
  ⟨l.trans h.sub,fun _ z => h.two _ (l z),fun _ _ _ u v => h.uniq (l u) (l v)⟩

theorem Match.mono (h : Match G M) (l : G ⊆ F) : Match F M :=
  ⟨h.sub.trans l,h.two,h.uniq⟩

theorem Match.count (h : Match G M) : (verts M).card = 2*M.card := by
  have d : (↑M : Set (Finset V)).PairwiseDisjoint id := by
    intro a ha b hb ne
    exact disjoint_left.mpr fun _ i j => ne (h.uniq ha hb i j)
  unfold verts
  rw [card_biUnion d,sum_congr rfl (show ∀ i ∈ M, (id i).card = 2 from h.two)]
  simp [Nat.mul_comm]

theorem Match.merge (u : Match G M) (v : Match G F) (d : Disjoint (verts M) (verts F)) :
    Match G (M ∪ F) := by
  refine ⟨union_subset u.sub v.sub,fun e h => (mem_union.mp h).elim (u.two e) (v.two e),?_⟩
  intro a b i ha hb l r
  rcases mem_union.mp ha with p|p <;> rcases mem_union.mp hb with q|q
  · exact u.uniq p q l r
  · exact (disjoint_left.mp d (memV.mpr ⟨a,p,l⟩) (memV.mpr ⟨b,q,r⟩)).elim
  · exact (disjoint_left.mp d (memV.mpr ⟨b,q,r⟩) (memV.mpr ⟨a,p,l⟩)).elim
  exact v.uniq p q l r

theorem Match.separate (h : Match G M) (p : A ⊆ M) (q : B ⊆ M) (d : Disjoint A B) :
    Disjoint (verts A) (verts B) := by
  apply disjoint_left.mpr
  intro i l r
  obtain ⟨a,u,v⟩ := memV.mp l
  obtain ⟨b,s,t⟩ := memV.mp r
  exact disjoint_left.mp d u ((h.uniq (p u) (q s) v t).symm ▸ s)

def hit (M A : Edges V) := M.filter fun e => ∃ x ∈ e, x ∈ verts A

theorem hitSub (M A : Edges V) : hit M A ⊆ M := filter_subset _ _

theorem hitMono (u : A ⊆ B) : hit M A ⊆ hit M B := by
  intro e m
  obtain ⟨s,x,l,r⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨s,x,l,vmono u r⟩

theorem hitSelf (m : Match G M) (p : e ∈ M) (q : e ∈ A) : e ∈ hit M A := by
  obtain ⟨x,l⟩ := card_pos.mp (show 0 < e.card by rw [m.two _ p]; decide)
  exact mem_filter.mpr ⟨p,x,l,memV.mpr ⟨e,q,l⟩⟩

def matchings (G : Edges V) := G.powerset.filter (Match G)

theorem memM : M ∈ matchings G ↔ Match G M :=
  mem_filter.trans ⟨And.right,fun h => ⟨mem_powerset.mpr h.sub,h⟩⟩

def nu (G : Edges V) := (matchings G).sup card

theorem Match.le (m : Match G M) : M.card ≤ nu G := le_sup (f := card) (memM.mpr m)

structure MaxM (G F : Edges V) : Prop extends Match G F where
  size : F.card = nu G

theorem maximum (G : Edges V) : ∃ F, MaxM G F := by
  obtain ⟨F,h,u⟩ := exists_max_image (matchings G) card ⟨_,memM.mpr (blank G)⟩
  exact ⟨F,memM.mp h,le_antisymm (memM.mp h).le (Finset.sup_le u)⟩

def Allowed (G : Edges V) (e : Finset V) := ∃ F, MaxM G F ∧ e ∈ F
def Forced (G : Edges V) (e : Finset V) := ∀ F, MaxM G F → e ∈ F

def degreeOne (G : Edges V) (e : Finset V) :=
  ∀ x ∈ e, ∀ f, Allowed G f → x ∈ f → e = f

theorem forcedIff (h : MaxM G F) (p : e ∈ F) : Forced G e ↔ degreeOne G e := by
  constructor
  · rintro d x l f ⟨K,k,t⟩ r
    exact k.uniq (d _ k) t l r
  intro d K k
  by_contra ne
  have dis : Disjoint e (verts K) := by
    apply disjoint_left.mpr
    intro x l r
    obtain ⟨f,q,z⟩ := memV.mp r
    exact ne ((d x l f ⟨_,k,q⟩ z).symm ▸ q)
  have s : Match G {e} := h.part (singleton_subset_iff.mpr p)
  have t := (s.merge k.toMatch (by simpa [verts] using dis)).le
  rw [singleton_union,card_insert_of_notMem ne,k.size] at t
  omega

end TopEnd
