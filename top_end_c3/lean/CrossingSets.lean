module
public import Restoration

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

def indices (G : Edges V) (X S : Finset V) := (completions G X).image (fun F => boundary F S)
def conditional (G : Edges V) (X S : Finset V) (J : Edges V) :=
  (completions G X).filter (fun F => boundary F S = J)
def vector (G : Edges V) (X S : Finset V) (A J : Edges V) :=
  (conditional G X S J).sup (fun F => (F ∩ A).card)

theorem indexMem : A ∈ indices G X S ↔ ∃ F, PM G X F ∧ boundary F S = A := by
  simp [indices,memCompletions]

theorem indexBound (b : (boundary (Hgraph G X) S).card ≤ D₀ h) :
    (indices G X S).card ≤ 2^(D₀ h) := by
  have sub : indices G X S ⊆ (boundary (Hgraph G X) S).powerset := by
    intro J t
    obtain ⟨F,p,rfl⟩ := indexMem.mp t
    exact mem_powerset.mpr (filter_subset_filter _ (allowedPM p))
  exact (card_le_card sub).trans (by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) b)

theorem insideExact (p : PM G X F) (s : S ⊆ X) :
    verts (inside F S) = S \ verts (boundary F S) := by
  ext x
  constructor
  · intro t
    obtain ⟨e,j,k⟩ := memV.mp t
    obtain ⟨i,r⟩ := mem_filter.mp j
    refine mem_sdiff.mpr ⟨r k,?_⟩
    intro b
    obtain ⟨f,u,v⟩ := memV.mp b
    obtain ⟨l,c⟩ := mem_filter.mp u
    exact crossesOutside (p.1.two _ l) c ((p.1.uniq i l k v) ▸ r)
  intro j
  obtain ⟨u,v⟩ := mem_sdiff.mp j
  obtain ⟨f,i,k⟩ := memV.mp (p.2.symm.subset (s u))
  exact memV.mpr ⟨f,mem_filter.mpr ⟨i,(crossOrInside (p.1.two _ i) k u).resolve_right
    (fun c => v (memV.mpr ⟨_,mem_filter.mpr ⟨i,c⟩,k⟩))⟩,k⟩

def exchange (F M : Edges V) (S : Finset V) := (F \ inside F S) ∪ inside M S

theorem exactSplice (p : PM G X F) (q : PM G X M) (s : S ⊆ X)
    (same : boundary F S = boundary M S) : PM G X (exchange F M S) := by
  have r := insideExact p s
  rw [same,← insideExact q s] at r
  have sub : inside F S ⊆ F := filter_subset _ _
  have v := complementVerts p.1 sub
  rw [r] at v
  exact ⟨(p.1.part sdiff_subset).merge (insidePart q.1 S)
    (by rw [v]; exact sdiff_disjoint),by
      rw [exchange,joinVerts,v,p.2,sdiff_union_of_subset ((insideVerts _ _).trans s)]⟩

theorem exchangeOut (u : ¬ e ⊆ S) : e ∈ exchange F M S ↔ e ∈ F := by
  simp [exchange,inside,u]

theorem exchangeIn (u : e ⊆ S) : e ∈ exchange F M S ↔ e ∈ M := by
  simp [exchange,inside,u]

theorem exchangeOuter (p : PM G X F) (q : PM G X M) (s : S ⊆ X) (t : S ⊆ T)
    (same : boundary F S = boundary M S) : boundary (exchange F M S) T = boundary F T := by
  ext e
  by_cases u : e ⊆ S
  · have z : ∀ A, Match G A → e ∉ boundary A T := fun _ m a =>
      crossesOutside (m.two _ (mem_filter.mp a).1) (mem_filter.mp a).2 (u.trans t)
    exact iff_of_false (z _ (exactSplice p q s same).1) (z _ p.1)
  simp [boundary,exchangeOut u]

theorem checkIndex (s : S ⊆ X) :
    A ∈ indices G X S ↔ Match G A ∧ verts A ⊆ X ∧ boundary A S = A ∧
      HasPM G (S \ verts A) ∧ HasPM G ((X \ S) \ verts A) := by
  constructor
  · intro u
    obtain ⟨F,p,rfl⟩ := indexMem.mp u
    have b : boundary F S ⊆ F := filter_subset _ _
    refine ⟨p.1.part b,(vmono b).trans p.2.subset,filter_true_of_mem
      (fun _ i => (mem_filter.mp i).2),⟨_,insidePart p.1 _,insideExact p s⟩,?_⟩
    rw [← complementBoundary p.1.two p.2.subset S]
    exact ⟨_,insidePart p.1 _,insideExact p sdiff_subset⟩
  rintro ⟨m,a,h,⟨F,p⟩,⟨M,q⟩⟩
  have d : Disjoint (S \ verts A) ((X \ S) \ verts A) :=
    disjoint_sdiff.mono sdiff_subset sdiff_subset
  have pm := joinPM p q d
  have eq : (S \ verts A) ∪ ((X \ S) \ verts A) = X \ verts A := by ext; simp; grind
  rw [eq] at pm
  have f := joinPM pm (show PM G (verts A) A from ⟨m,rfl⟩) sdiff_disjoint
  rw [sdiff_union_of_subset a] at f
  refine indexMem.mpr ⟨_,f,Subset.antisymm ?_ (fun e i => mem_filter.mpr ⟨mem_union_right _ i,
    (mem_filter.mp (h.symm.subset i)).2⟩)⟩
  intro e j
  obtain ⟨i,c⟩ := mem_filter.mp j
  rcases mem_union.mp i with k|k
  · rcases mem_union.mp k with l|l
    · exact (crossesOutside (p.1.two _ l) c (fun _ t =>
        (mem_sdiff.mp (p.2.subset (memV.mpr ⟨_,l,t⟩))).1)).elim
    obtain ⟨x,u,v⟩ := not_disjoint_iff.mp (mem_filter.mp (touchingCross j)).2
    exact ((mem_sdiff.mp (mem_sdiff.mp (q.2.subset (memV.mpr ⟨_,l,u⟩))).1).2 v).elim
  exact k

theorem vecLe (ok : Score G X A h) (S : Finset V) (J : Edges V) : vector G X S A J ≤ h :=
  Finset.sup_le fun F i => ok F (memCompletions.mp (mem_filter.mp i).1)

theorem leVec (p : PM G X F) (A : Edges V) (S : Finset V) :
    (F ∩ A).card ≤ vector G X S A (boundary F S) :=
  Finset.le_sup (f := fun R => (R ∩ A).card) (mem_filter.mpr ⟨memCompletions.mpr p,rfl⟩)

theorem conditionalBest (p : PM G X F) (A : Edges V) (S : Finset V) :
    ∃ M, PM G X M ∧ boundary F S = boundary M S ∧
      vector G X S A (boundary F S) ≤ (M ∩ A).card := by
  obtain ⟨M,j,b⟩ := exists_max_image (conditional G X S (boundary F S))
    (fun R => (R ∩ A).card) ⟨F,mem_filter.mpr ⟨memCompletions.mpr p,rfl⟩⟩
  exact ⟨M,memCompletions.mp (mem_filter.mp j).1,(mem_filter.mp j).2.symm,Finset.sup_le b⟩

theorem scoreVector : Score G X A h ↔ ∀ J, vector G X S A J ≤ h :=
  ⟨fun a => vecLe a S,fun b _ p => (leVec p A S).trans (b _)⟩

theorem vecMono {C : Edges V} (s : S ⊆ X) (t : S ⊆ T)
    (va : verts A ⊆ S) (vc : verts C ⊆ S) (out : ∀ e ∈ B, ¬ e ⊆ S)
    (same : vector G X S A = vector G X S C) (J : Edges V) :
    vector G X T (A ∪ B) J ≤ vector G X T (C ∪ B) J := by
  have sep (U : Edges V) (v : verts U ⊆ S) (e) (l : e ∈ U) : e ⊆ S :=
    fun _ i => v (memV.mpr ⟨_,l,i⟩)
  have add (U : Edges V) (v : verts U ⊆ S) (N : Edges V) :
      (N ∩ (U ∪ B)).card = (N ∩ U).card + (N ∩ B).card := by
    rw [inter_union_distrib_left,card_union_of_disjoint]
    exact disjoint_left.mpr fun e i j => out e (mem_inter.mp j).2 (sep _ v _ (mem_inter.mp i).2)
  apply Finset.sup_le
  intro F j
  obtain ⟨u,rfl⟩ := mem_filter.mp j
  have p := memCompletions.mp u
  obtain ⟨M,q,r,b⟩ := conditionalBest p C S
  have a := leVec p A S
  rw [same] at a
  have v := leVec (exactSplice p q s r) (C ∪ B) T
  rw [exchangeOuter p q s t r,add _ vc,show exchange F M S ∩ C = M ∩ C from
    Subset.antisymm (fun e i => mem_inter.mpr ⟨(exchangeIn (sep _ vc _ (mem_inter.mp i).2)).mp
      (mem_inter.mp i).1,(mem_inter.mp i).2⟩)
      (fun e i => mem_inter.mpr ⟨(exchangeIn (sep _ vc _ (mem_inter.mp i).2)).mpr
        (mem_inter.mp i).1,(mem_inter.mp i).2⟩),
    show exchange F M S ∩ B = F ∩ B by
      ext e; by_cases i : e ∈ B
      · simp only [mem_inter,exchangeOut (out _ i)]
      simp [i]] at v
  rw [add _ va]
  exact (Nat.add_le_add_right (a.trans b) _).trans v

theorem vectorStep {C : Edges V} (s : S ⊆ X) (t : S ⊆ T)
    (va : verts A ⊆ S) (vc : verts C ⊆ S) (out : ∀ e ∈ B, ¬ e ⊆ S)
    (same : vector G X S A = vector G X S C) :
    vector G X T (A ∪ B) = vector G X T (C ∪ B) :=
  funext fun J => le_antisymm (vecMono s t va vc out same J) (vecMono s t vc va out same.symm J)

end C3
