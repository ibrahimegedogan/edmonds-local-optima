module
public import LargeColumn
public import DualMass

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

variable {w zt : Finset V → ℚ} {pot : V → ℚ} {r : ℚ}
  {s t : Finset V → ℚ}

def nodesOf (X : Finset V) (L : Edges V) := insert X L
def Parent (X : Finset V) (L : Edges V) (S T : Finset V) :=
  S ⊂ T ∧ T ∈ nodesOf X L ∧ ∀ U ∈ nodesOf X L, S ⊂ U → T ⊆ U

def nodePoint (zt : Finset V → ℚ) (U S : Finset V) := if U ⊆ S then zt S else 0
def label (zt : Finset V → ℚ) (x : V) (S : Finset V) := if x ∈ S then zt S else 0

def along (zt : Finset V → ℚ) (U : Finset V) (r : ℚ) (S : Finset V) :=
  if U = S then r else nodePoint zt U S

def dz (L : Edges V) (s t : Finset V → ℚ) := ∑ S ∈ L, |s S - t S|
def adjusted (L : Edges V) (pot : V → ℚ) (zt : Finset V → ℚ) (x : V) (t : Finset V → ℚ) :=
  pot x - dz L (label zt x) t
def IsLow (L : Edges V) (pot : V → ℚ) (zt : Finset V → ℚ) (h : ℕ) (X : Finset V)
    (t : Finset V → ℚ) := ∀ i ∈ X, adjusted L pot zt i t ≤ h
def Routes (L : Edges V) (zt : Finset V → ℚ) (x y : V) (t : Finset V → ℚ) :=
  dz L (label zt x) (label zt y) = dz L (label zt x) t + dz L (label zt y) t

theorem comparableAt (l : Reduced X L a) (d : Dual G X L w pot zt)
    (p : S ∈ nodesOf X L) (q : T ∈ nodesOf X L) (i : x ∈ S) (j : x ∈ T) :
    S ⊆ T ∨ T ⊆ S := by
  rcases mem_insert.mp p with e|u
  · subst S
    rcases mem_insert.mp q with rfl|v
    · exact .inl (Subset.refl _)
    exact .inr (d.1 _ v).1
  rcases mem_insert.mp q with e|v
  · subst T; exact .inl (d.1 _ u).1
  exact (l.1 _ u _ v).imp_right fun u => u.resolve_right (fun h => disjoint_left.mp h i j)

theorem parentUnique (l : Reduced X L a) (d : Dual G X L w pot zt) (u : U ∈ L) :
    ∃! T, Parent X L U T := by
  have sub := (d.1 _ u).1
  have big := (l.2 _ u).2.2
  rw [card_sdiff_of_subset sub] at big
  have lt : U ⊂ X := ⟨sub,fun h => by have := card_le_card h; omega⟩
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < U.card by have := (l.2 _ u).2.1; omega)
  obtain ⟨T,p,v⟩ := exists_min_image ((nodesOf X L).filter (U ⊂ ·)) card
    ⟨X,mem_filter.mpr ⟨mem_insert_self _ _,lt⟩⟩
  obtain ⟨j,k⟩ := mem_filter.mp p
  have least (S) (q : S ∈ nodesOf X L) (b : U ⊂ S) : T ⊆ S :=
    (comparableAt l d j q (k.1 i) (b.1 i)).elim id fun h =>
      (eq_of_subset_of_card_le h (v S (mem_filter.mpr ⟨q,b⟩))).symm.subset
  exact ⟨_,⟨k,j,least⟩,fun _ h => Subset.antisymm (h.2.2 _ j k) (least _ h.2.1 h.1)⟩

theorem labelNode (l : Reduced X L a) (d : Dual G X L w pot zt) (i : x ∈ X) :
    ∃ U ∈ nodesOf X L, x ∈ U ∧ (∀ S ∈ nodesOf X L, x ∈ S → U ⊆ S) ∧
      ∀ S ∈ L, label zt x S = nodePoint zt U S := by
  obtain ⟨U,p,v⟩ := exists_min_image ((nodesOf X L).filter (x ∈ ·)) card
    ⟨X,mem_filter.mpr ⟨mem_insert_self _ _,i⟩⟩
  obtain ⟨j,k⟩ := mem_filter.mp p
  have least (S) (q : S ∈ nodesOf X L) (b : x ∈ S) : U ⊆ S :=
    (comparableAt l d j q k b).elim id fun h =>
      (eq_of_subset_of_card_le h (v S (mem_filter.mpr ⟨q,b⟩))).symm.subset
  refine ⟨_,j,k,least,fun S q => ?_⟩
  simp only [label,nodePoint,show x ∈ S ↔ U ⊆ S from
    ⟨least _ (mem_insert_of_mem q),fun h => h k⟩]

theorem parentPoint (p : Parent X L U T) (i : S ∈ L) :
    along zt U 0 S = nodePoint zt T S := by
  by_cases e : U = S
  · subst S
    simp [along,nodePoint,p.1.2]
  have iff : U ⊆ S ↔ T ⊆ S := ⟨fun h =>
    p.2.2 _ (mem_insert_of_mem i) (Finset.ssubset_iff_subset_ne.mpr ⟨h,e⟩),p.1.1.trans⟩
  simp [along,e,nodePoint,iff]

theorem dzSelf : dz L t t = 0 := by simp [dz]
theorem dzSym : dz L s t = dz L t s := sum_congr rfl fun _ _ => abs_sub_comm _ _
theorem dzTriangle {u : Finset V → ℚ} : dz L s t ≤ dz L s u + dz L t u := by
  unfold dz
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => by rw [abs_sub_comm (t _)]; exact abs_sub_le _ _ _

theorem dzLabel (d : Dual G X L w pot zt) (ne : x ≠ y) :
    dz L (label zt x) (label zt y) = loadCut L zt {x,y} := by
  apply sum_congr rfl
  intro S i
  have n := (d.1 S i).2.2
  by_cases u : x ∈ S <;> by_cases v : y ∈ S <;>
    simp [label,u,v,pairCross ne,abs_of_nonneg n]

theorem alongLength (i : U ∈ L) (r q : ℚ) :
    dz L (along zt U r) (along zt U q) = |r-q| := by
  rw [dz,sum_eq_single_of_mem U i]
  · simp [along]
  intro S _ ne
  simp [along,Ne.symm ne]

theorem crossRoutes (l : Laminar L) (u : U ∈ L) (i : x ∈ U) (j : y ∉ U)
    (a : 0 ≤ r) (b : r ≤ zt U) : Routes L zt x y (along zt U r) := by
  unfold Routes dz
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro S q
  by_cases eq : U = S
  · subst S
    simp [label,along,i,j,abs_of_nonneg a,abs_of_nonneg (a.trans b),abs_of_nonneg (sub_nonneg.mpr b)]
  rcases l _ u _ q with h|h|h
  · simp [along,eq,nodePoint,h,label,h i,abs_sub_comm (zt S)]
  · have ns : y ∉ S := fun k => j (h k)
    have n : ¬ U ⊆ S := fun p => eq (Subset.antisymm p h)
    simp [along,eq,nodePoint,n,label,ns]
  have n : ¬ U ⊆ S := fun p => disjoint_left.mp h i (p i)
  simp [along,eq,nodePoint,n,label,disjoint_left.mp h i]

theorem adjustedDeletion (d : Dual G X L w pot zt) (val : tau X L pot zt ≤ h)
    (i : x ∈ X) (j : y ∈ X) (ne : x ≠ y) (p : HasPM G (X \ {x,y})) (t : Finset V → ℚ) :
    adjusted L pot zt x t + adjusted L pot zt y t ≤ h := by
  have e := deleteMetric d i j ne p
  rw [← dzLabel d ne] at e
  unfold adjusted
  linarith [show dz L (label zt x) (label zt y) ≤ dz L (label zt x) t +
    dz L (label zt y) t from dzTriangle]

theorem adjustedEdge (d : Dual G X L w pot zt) (e : adj G x y) (r : Routes L zt x y t) :
    w {x,y} ≤ adjusted L pot zt x t + adjusted L pot zt y t := by
  have k := dualEdge d e
  rw [← dzLabel d e.1,r] at k
  unfold adjusted
  linarith

theorem edgeSpan (d : Dual G X L w pot zt) (e : adj G x y) (i : x ∈ X) (j : y ∈ X)
    (a : IsLow L pot zt h X s) (b : IsLow L pot zt h X t)
    (path : dz L (label zt x) (label zt y) =
      dz L (label zt x) s + dz L s t + dz L (label zt y) t) :
    dz L s t ≤ 2*h := by
  have k := dualEdge d e
  rw [← dzLabel d e.1,path] at k
  have p := a _ i
  have q := b _ j
  unfold adjusted at p q
  linarith [(d.2 _ e.2).1]

end C3
