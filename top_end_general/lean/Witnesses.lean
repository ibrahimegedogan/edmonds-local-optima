module
public import DeficientBound

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z : V} {h k n : ℕ}


theorem weakHall [DecidableEq V] (m : Match G M) (s : S ⊆ X) (p : (X \ verts M).card ≤ k)
    (nb : ∀ x ∈ S, ∀ y, adj G x y → y ∈ T) (a : A ⊆ M) (r : Disjoint S (verts A)) :
    S.card ≤ (T \ verts A).card + k := by
  have b : (S \ verts M).card ≤ k :=
    (card_le_card (sdiff_subset_sdiff s (Subset.refl _))).trans p
  have q : S ∩ verts M ⊆ verts (M \ A) := by
    intro x j
    obtain ⟨u,v⟩ := mem_inter.mp j
    obtain ⟨e,i,d⟩ := memV.mp v
    exact memV.mpr ⟨e,mem_sdiff.mpr ⟨i,fun t =>
      disjoint_left.mp r u (memV.mpr ⟨_,t,d⟩)⟩,d⟩
  have h := matesCount (m.part sdiff_subset) q
  have sub : nbrs G (verts (M \ A)) (S ∩ verts M) ⊆ T \ verts A := by
    intro y j
    obtain ⟨v,x,i,d⟩ := inNbrs.mp j
    exact mem_sdiff.mpr ⟨nb x (mem_inter.mp i).1 y d,
      disjoint_left.mp (m.separate sdiff_subset a sdiff_disjoint) v⟩
  have := h.trans (card_le_card sub)
  have := card_sdiff_add_card_inter S (verts M)
  omega

def checkM (G M : Edges ℕ) : Bool :=
  decide (M ⊆ G ∧ (∀ e ∈ M, e.card = 2) ∧
    ∀ e ∈ M, ∀ f ∈ M, ∀ x ∈ e, x ∈ f → e = f)

theorem readM {G M : Edges ℕ} (c : checkM G M = true) : Match G M := by
  unfold checkM at c
  obtain ⟨s,t,q⟩ := of_decide_eq_true c
  exact ⟨s,t,fun _ _ _ i j u v => q _ i _ j _ u v⟩

def checkHall (G : Edges ℕ) (S T : Finset ℕ) : Bool :=
  decide (∀ e ∈ G, ∀ x ∈ e, ∀ y ∈ e, x ∈ S → x ≠ y → y ∈ T)

theorem readHall {G : Edges ℕ} {S T : Finset ℕ} (c : checkHall G S T = true) :
    ∀ x ∈ S, ∀ y, adj G x y → y ∈ T := by
  unfold checkHall at c
  intro x i y a
  exact of_decide_eq_true c _ a.2 x (by simp) y (by simp) i a.1

def checkPairs (M : Edges ℕ) (C : Finset (Finset ℕ × Finset ℕ)) (d : ℕ) : Bool :=
  decide (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∃ p ∈ C,
    Disjoint p.1 (e ∪ f) ∧ (p.2 \ (e ∪ f)).card + d < p.1.card)

theorem readPairs {G M F : Edges ℕ} {X : Finset ℕ} {C : Finset (Finset ℕ × Finset ℕ)}
    (p : ∀ c ∈ C, c.1 ⊆ X ∧ checkHall G c.1 c.2 = true)
    (c : checkPairs M C k = true) (m : Match G F) (b : (X \ verts F).card ≤ k) :
    (F ∩ M).card ≤ 1 := by
  apply card_le_one.mpr
  intro e i f j
  by_contra d
  unfold checkPairs at c
  obtain ⟨t,l,a,u⟩ := of_decide_eq_true c e (mem_inter.mp i).2 f (mem_inter.mp j).2 d
  have h := weakHall m (p t l).1 b (readHall (p t l).2)
    (by simp [insert_subset_iff,(mem_inter.mp i).1,(mem_inter.mp j).1] : ({e,f} : Edges ℕ) ⊆ F)
    (by rw [show verts ({e,f} : Edges ℕ) = e ∪ f by ext; simp [memV]]; exact a)
  simp only [show verts ({e,f} : Edges ℕ) = e ∪ f by ext; simp [memV]] at h
  omega

def nine : Edges ℕ := {{0,1},{0,2},{0,3},{0,4},{0,5},{1,2},{1,3},{1,4},{1,5},
  {2,3},{2,4},{2,5},{3,4},{3,5},{4,5},{6,0},{6,1},{7,2},{7,3},{8,4},{8,5}}

def nineW : Edges ℕ := {{0,1},{2,3},{4,5}}

def nineTests : Finset (Finset ℕ × Finset ℕ) :=
  {({6,7},{0,1,2,3}),({6,8},{0,1,4,5}),({7,8},{2,3,4,5})}

def nodes (W : Edges ℕ) := W.biUnion id

theorem nodesEq (W : Edges ℕ) : verts W = nodes W := by
  ext x
  simp [nodes,memV]

theorem pmMiss (m : PM G (X.erase z) M) :
    ∀ x ∈ X, x ∉ verts M → x = z := by
  intro x i o
  by_contra d
  exact o (m.2.symm ▸ mem_erase.mpr ⟨d,i⟩)

def overlapLE (F M : Edges V) := (F ∩ M).card ≤ 1

theorem overlapIntro {F M : Edges V} (k : ∀ e ∈ F, ∀ f ∈ F, e ∈ M → f ∈ M → e = f) :
    overlapLE F M :=
  card_le_one.mpr (fun e i f j => k e (mem_inter.mp i).1 f (mem_inter.mp j).1
    (mem_inter.mp i).2 (mem_inter.mp j).2)

theorem lowBridge {F M : Edges V} [DecidableEq V] (h : (F ∩ M).card ≤ 1) :
    overlapLE F M := by
  have k : ∀ e ∈ F, ∀ f ∈ F, e ∈ M → f ∈ M → e = f :=
    fun e i f j u v => card_le_one.mp h e (mem_inter.mpr ⟨i,u⟩) f (mem_inter.mpr ⟨j,v⟩)
  exact overlapIntro k

theorem lowTest {X : Finset ℕ} {G M : Edges ℕ}
    (t : ∀ F, Match G F → (X \ verts F).card ≤ 1 → (F ∩ M).card ≤ 1) :
    Low G M X := by
  intro z _ F m
  have b : (X \ verts F).card ≤ 1 := by
    apply card_le_one.mpr
    intro x p y q
    exact (pmMiss m x (mem_sdiff.mp p).1 (mem_sdiff.mp p).2).trans
      (pmMiss m y (mem_sdiff.mp q).1 (mem_sdiff.mp q).2).symm
  exact lowBridge (t F m.1 b)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
theorem nineScore : Low nine nineW (range 9) := by
  apply lowTest
  intro F m b
  exact readPairs (C := nineTests) (M := nineW) (X := range 9) (k := 1)
    (by decide) (by decide) m b

theorem nineSize : Match nine nineW ∧ nineW.card = 3 ∧
    (range 9 \ verts nineW).card = 3 := by
  exact ⟨readM (by decide),by decide,by rw [nodesEq]; decide⟩


def ninePM : ℕ → Edges ℕ
  | 0 => {{6,1},{7,2},{8,4},{3,5}}
  | 1 => {{6,0},{7,2},{8,4},{3,5}}
  | 2 => {{6,0},{7,3},{8,4},{1,5}}
  | 3 => {{6,0},{7,2},{8,4},{1,5}}
  | 4 => {{6,0},{7,2},{8,5},{1,3}}
  | 5 => {{6,0},{7,2},{8,4},{1,3}}
  | 6 => {{7,2},{8,4},{0,1},{3,5}}
  | 7 => {{6,0},{8,4},{1,2},{3,5}}
  | _ => {{6,0},{7,2},{1,3},{4,5}}

theorem readFC {X : Finset ℕ} {G : Edges ℕ} (q : ℕ → Edges ℕ) (ne : X.Nonempty)
    (c : ∀ x ∈ X, checkM G (q x) = true ∧ nodes (q x) = X.erase x) :
    FC G X := by
  refine ⟨ne,?_⟩
  intro x i
  refine ⟨q x,readM (c x i).1,?_⟩
  rw [nodesEq,(c x i).2]
  ext
  simp

theorem nineFC : FC nine (range 9) :=
  readFC ninePM ⟨0,by decide⟩ (by decide)

def ports : Edges ℕ := {
  {0,5},{0,6},{0,7},{0,8},{0,9},{0,10},{0,11},
  {1,5},{1,6},{1,7},{1,8},{1,9},{1,10},{1,11},
  {2,5},{2,6},{2,7},{2,8},{2,9},{2,10},{2,11},
  {3,5},{3,6},{3,7},{3,10},{3,11},
  {4,5},{4,6},{4,7},{4,10},{4,11},{10,11}}

def portW : Edges ℕ := {{0,5},{1,6},{2,7},{3,10},{4,11}}
def portTests : Finset (Finset ℕ × Finset ℕ) :=
  {({5,6,7,8,9},{0,1,2,3,4}),({8,9},{0,1,2}),
    ({5,6,8,9},{0,1,2,3,4}),({5,7,8,9},{0,1,2,3,4}),({6,7,8,9},{0,1,2,3,4})}

theorem portPairs {F : Edges ℕ} (m : Match ports F) (v : verts F = range 12) :
    (F ∩ portW).card ≤ 1 := by
  exact readPairs (C := portTests) (M := portW) (X := range 12) (k := 0)
    (by decide) (by decide) m (by simp [v])


theorem maxOn (sub : verts G ⊆ X) (p : PM G X F) :
    nu G = F.card ∧ ∀ M, MaxM G M ↔ PM G X M := by
  have b (M) (m : Match G M) : M.card ≤ F.card := by
    have h := card_le_card ((vmono m.sub).trans sub)
    rw [m.count,← p.2,p.1.count] at h
    omega
  obtain ⟨L,l⟩ := maximum G
  have t := b _ l.toMatch
  rw [l.size] at t
  have eq := le_antisymm t p.1.le
  refine ⟨eq,?_⟩
  intro M
  constructor
  · intro m
    exact ⟨m.toMatch,eq_of_subset_of_card_le ((vmono m.sub).trans sub)
      (by rw [m.count,m.size,eq,← p.2,p.1.count])⟩
  intro m
  have h := m.1.count
  rw [m.2,← p.2,p.1.count] at h
  exact ⟨m.1,by omega⟩

def portsPM : Edges ℕ := {{0,8},{1,9},{2,7},{3,5},{4,6},{10,11}}

theorem portMax : nu ports = 6 ∧ ∀ M, MaxM ports M ↔ PM ports (range 12) M := by
  have h := maxOn (G := ports) (X := range 12) (F := portsPM)
    (by rw [nodesEq]; decide) ⟨readM (by decide),by rw [nodesEq]; decide⟩
  exact ⟨h.1.trans (by decide),h.2⟩

theorem portGood : good ports portW := by
  refine ⟨readM (by decide),by rw [portMax.1]; decide,?_⟩
  apply bestLe
  intro F m i
  exact lowBridge (portPairs m ((portMax.2 F).mp ⟨m,i⟩).2)

theorem portContacts : ∀ i ∈ range 5, ({i,10} : Finset ℕ) ∈ ports ∧
    ({i,11} : Finset ℕ) ∈ ports := by decide

theorem portForbidden : ∀ i ∈ range 5, ∀ j ∈ ({10,11} : Finset ℕ),
    ¬ Allowed ports {i,j} := by
  rintro i a j b ⟨F,m,t⟩
  have c : (range 12 \ verts F).card ≤ 0 := by simp [((portMax.2 F).mp m).2]
  have d : ∀ i ∈ range 5, ∀ j ∈ ({10,11} : Finset ℕ),
      Disjoint ({5,6,7,8,9} : Finset ℕ) {i,j} ∧ (range 5 \ {i,j}).card < 5 := by decide
  have h := weakHall m.toMatch (S := {5,6,7,8,9}) (T := range 5) (by decide) c
    (readHall (by decide)) (singleton_subset_iff.mpr t)
    (by rw [nodesEq]; simpa [nodes] using (d i a j b).1)
  rw [nodesEq,show nodes ({{i,j}} : Edges ℕ) = {i,j} by simp [nodes],
    show ({5,6,7,8,9} : Finset ℕ).card = 5 by decide] at h
  have := (d i a j b).2
  omega

end General
