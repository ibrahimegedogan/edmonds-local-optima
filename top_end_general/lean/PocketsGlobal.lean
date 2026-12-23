module
public import TightChain

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z : V} {h k n : ℕ}


def available (G : Edges V) (S : Finset V) := G.filter fun e => Disjoint e S

theorem availableIff : Match (available G S) M ↔ Match G M ∧ Disjoint (verts M) S := by
  constructor
  · intro m
    refine ⟨m.mono (filter_subset _ _),disjoint_left.mpr ?_⟩
    intro x j d
    obtain ⟨e,i,p⟩ := memV.mp j
    exact disjoint_left.mp (mem_filter.mp (m.sub i)).2 p d
  rintro ⟨m,d⟩
  exact ⟨fun e i => mem_filter.mpr ⟨m.sub i,d.mono_left
    (fun _ j => memV.mpr ⟨_,i,j⟩)⟩,m.two,m.uniq⟩

theorem disjointEdges (m : Match G M) (d : Disjoint (verts M) (verts A)) :
    Disjoint M A := by
  apply disjoint_left.mpr
  intro e i j
  obtain ⟨x,l⟩ := card_pos.mp (by rw [m.two _ i]; decide : 0 < e.card)
  exact disjoint_left.mp d (memV.mpr ⟨_,i,l⟩) (memV.mpr ⟨_,j,l⟩)

def Extendible (G A : Edges V) :=
  Match G A ∧ nu (available G (verts A)) + A.card = nu G

theorem maxQuery : Extendible G A ↔ ∃ M, MaxM G M ∧ A ⊆ M := by
  obtain ⟨F,q⟩ := maximum (available G (verts A))
  obtain ⟨f,d⟩ := availableIff.mp q.toMatch
  have st (a : Match G A) : Match G (F ∪ A) ∧ (F ∪ A).card =
      nu (available G (verts A)) + A.card :=
    ⟨f.merge a d,by rw [card_union_of_disjoint (disjointEdges f d),q.size]⟩
  constructor
  · rintro ⟨a,b⟩
    exact ⟨_,⟨(st a).1,(st a).2.trans b⟩,subset_union_right⟩
  rintro ⟨M,m,s⟩
  have a := m.part s
  have h : Match (available G (verts A)) (M \ A) := availableIff.mpr
    ⟨m.part sdiff_subset,m.separate sdiff_subset s sdiff_disjoint⟩
  have u := h.le
  rw [card_sdiff_of_subset s,m.size] at u
  have v := (st a).1.le
  rw [(st a).2] at v
  exact ⟨a,by omega⟩

def supported (G : Edges V) := G.filter (Allowed G)

def Trial (G A : Edges V) :=
  Match (supported G) A ∧ A.card + 1 ≤ nu G ∧
  (∀ e ∈ A, ∀ f ∈ A, Extendible G {e,f} → e = f) ∧
  nu G ≤ nu (available (forb G) (verts A)) + A.card + 1

theorem trialFrom (w : good G M) : Trial G (M.filter (Allowed G)) := by
  let J := M.filter (Allowed G)
  have r : J ⊆ M := filter_subset _ _
  have q := w.1.part r
  have sub : J ⊆ supported G := fun e i => mem_filter.mpr
    ⟨w.1.sub (r i),(mem_filter.mp i).2⟩
  refine ⟨⟨sub,q.two,q.uniq⟩,Nat.add_le_add_right (card_le_card r) 1 |>.trans w.2.1.le,?_,?_⟩
  · intro e i f j h
    obtain ⟨F,m,s⟩ := maxQuery.mp h
    exact (pairScore _ _).mp w.2.2 F m _ (r i) _ (r j)
      (s (mem_insert_self _ _)) (s (by simp))
  have a := w.1.part (show M \ J ⊆ M from sdiff_subset)
  have k : Match (forb G) (M \ J) := by
    refine ⟨?_,a.two,a.uniq⟩
    intro e i
    obtain ⟨t,u⟩ := mem_sdiff.mp i
    exact mem_filter.mpr ⟨w.1.sub t,fun h => u (mem_filter.mpr ⟨t,h⟩)⟩
  have b := (availableIff.mpr ⟨k,w.1.separate sdiff_subset r sdiff_disjoint⟩).le
  rw [card_sdiff_of_subset r] at b
  change nu G ≤ nu (available (forb G) (verts J)) + J.card + 1
  have := w.2.1
  omega

theorem trialTo (t : Trial G A) : ∃ M, good G M := by
  obtain ⟨a,s,h,b⟩ := t
  obtain ⟨F,q⟩ := maximum (available (forb G) (verts A))
  obtain ⟨B,r,u⟩ := exists_subset_card_eq (s := F) (n := nu G - (A.card+1))
    (by rw [q.size]; omega)
  obtain ⟨f,d⟩ := availableIff.mp (q.part r)
  have g : Match G A := a.mono (filter_subset _ _)
  have m := (f.mono (show forb G ⊆ G from filter_subset _ _)).merge g d
  refine ⟨_,m,by rw [card_union_of_disjoint (disjointEdges f d),u]; omega,?_⟩
  apply (pairScore _ _).mpr
  intro L l e i j k p y
  have sub (v) (z : v ∈ B ∪ A) (o : v ∈ L) : v ∈ A :=
    (mem_union.mp z).resolve_left fun w => (mem_filter.mp (f.sub w)).2 ⟨_,l,o⟩
  exact h _ (sub e i p) _ (sub j k y) (maxQuery.mpr ⟨_,l,by simp [insert_subset_iff,p,y]⟩)

theorem trials (G : Edges V) : (∃ M, good G M) ↔ ∃ A, Trial G A :=
  ⟨fun ⟨_,w⟩ => ⟨_,trialFrom w⟩,fun ⟨_,t⟩ => trialTo t⟩

theorem capGood (s : Simple G) (c : Capped G X K 1) (l : 2 ≤ nu G) :
    (∃ M, good G M) ↔ ∃ M, good (trim G X K) M := by
  let H := trim G X K
  have t : nu H = nu G := capNu s c
  constructor
  · rintro ⟨M,m,a,b⟩
    obtain ⟨F,f,u,v⟩ := (capSpectrum s c M.card (ell G M)).mp ⟨_,m,rfl,rfl⟩
    have q : F.card+1 = nu H := by omega
    have p := (test m a (by decide : 0 < 2) l).mpr b
    exact ⟨_,f,q,(test f q (by decide : 0 < 2) (by change 2 ≤ nu H; omega)).mp
      (by rw [v,capNu s c]; exact p)⟩
  rintro ⟨F,f,a,b⟩
  obtain ⟨M,m,u,v⟩ := (capSpectrum s c F.card (ell H F)).mpr ⟨_,f,rfl,rfl⟩
  change F.card + 1 = nu H at a
  have q : M.card+1 = nu G := by omega
  have p := (test f a (by decide : 0 < 2) (by change 2 ≤ nu H; omega)).mpr b
  exact ⟨_,m,q,(test m q (by decide : 0 < 2) l).mp (by rw [v,← t]; exact p)⟩


theorem supportedMax (m : MaxM G M) : Match (supported G) M :=
  ⟨fun _ i => mem_filter.mpr ⟨m.sub i,_,m,i⟩,m.two,m.uniq⟩

theorem closedEdge (v : verts G ⊆ X) (p : Closed G X S) (m : Match G M)
    (i : e ∈ M) (j : x ∈ e) (l : x ∈ S) : e ⊆ S := by
  intro y t
  by_cases h : x = y
  · exact h ▸ l
  have eq : ({x,y} : Finset V) = e := eq_of_subset_of_card_le
    (by simp [insert_subset_iff,j,t]) (by rw [m.two _ i,card_pair h])
  exact p.2 _ l _ (v (memV.mpr ⟨_,m.sub i,t⟩)) ⟨h,eq.symm ▸ m.sub i⟩

theorem canJoin (v : verts G ⊆ X) (p : Closed (supported G) X S)
    (m : MaxM G M) (f : MaxM G F) :
    Match G ((M \ inside M S) ∪ inside F S) ∧
      ((M \ inside M S) ∪ inside F S).card =
        M.card - (inside M S).card + (inside F S).card := by
  have a := m.part (show M \ inside M S ⊆ M from sdiff_subset)
  have b := f.part (show inside F S ⊆ F from filter_subset _ _)
  have d : Disjoint (verts (M \ inside M S)) (verts (inside F S)) := by
    apply disjoint_left.mpr
    intro x u w
    obtain ⟨e,i,j⟩ := memV.mp u
    obtain ⟨_,t,z⟩ := memV.mp w
    obtain ⟨k,l⟩ := mem_sdiff.mp i
    have r : verts (supported G) ⊆ X := (vmono (filter_subset _ _)).trans v
    exact l (mem_filter.mpr ⟨k,closedEdge r p (supportedMax m) k j ((mem_filter.mp t).2 z)⟩)
  exact ⟨a.merge b d,by rw [card_union_of_disjoint (disjointEdges a d),
    card_sdiff_of_subset (show inside M S ⊆ M from filter_subset _ _)]⟩

theorem productMax (v : verts G ⊆ X) (p : Closed (supported G) X S)
    (m : MaxM G M) (f : MaxM G F) : MaxM G ((M \ inside M S) ∪ inside F S) := by
  obtain ⟨a,t⟩ := canJoin v p m f
  obtain ⟨b,u⟩ := canJoin v p f m
  have c := a.le
  have d := b.le
  have := m.size
  have := f.size
  have := card_le_card (show inside M S ⊆ M from filter_subset _ _)
  have := card_le_card (show inside F S ⊆ F from filter_subset _ _)
  exact ⟨a,by omega⟩

theorem trialLocal (v : verts G ⊆ X) (p : Closed (supported G) X S)
    (a : Trial G A) (u : x ∈ verts A) (w : x ∈ S) : verts A ⊆ S := by
  obtain ⟨e,i,j⟩ := memV.mp u
  have r : verts (supported G) ⊆ X := (vmono (filter_subset _ _)).trans v
  have b := closedEdge r p a.1 i j w
  obtain ⟨F,f,h⟩ := (mem_filter.mp (a.1.sub i)).2
  intro y t
  obtain ⟨g,k,l⟩ := memV.mp t
  by_contra d
  obtain ⟨M,m,o⟩ := (mem_filter.mp (a.1.sub k)).2
  have q := productMax v p m f
  have c := mem_union_right (M \ inside M S) (mem_filter.mpr ⟨h,b⟩ : e ∈ inside F S)
  have z := mem_union_left (inside F S) (mem_sdiff.mpr
    ⟨o,fun t => d ((mem_filter.mp t).2 l)⟩ : g ∈ M \ inside M S)
  have eq := a.2.2.1 _ i _ k (maxQuery.mpr ⟨_,q,insert_subset c (singleton_subset_iff.mpr z)⟩)
  exact d (b (eq.symm ▸ l))

theorem deficientClosed (v : verts G ⊆ X) :
    Closed (supported G) X (Dset G X ∪ Bset G X) := by
  refine ⟨union_subset (filter_subset _ _) (Bsub _ _),?_⟩
  intro x j y k a
  rcases mem_union.mp j with i|i
  · by_cases b : y ∈ Dset G X
    · exact mem_union_left _ b
    have t := memNb.mpr (show adj G x y from ⟨a.1,(mem_filter.mp a.2).1⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨_,i,t⟩,k⟩,b⟩)
  obtain ⟨M,m,t⟩ := (mem_filter.mp a.2).2
  have h : inside G X = G := filter_true_of_mem (fun e p _ l => v (memV.mpr ⟨_,p,l⟩))
  have q : MaxM (inside G X) M := by rw [h]; exact m
  exact mem_union_left _ (bMate q t (mem_insert_self _ _) (by simp) a.1.symm i)

def Regions (G : Edges V) (X : Finset V) :=
  Trial G ∅ ∨ (∃ e, Trial G {e}) ∨
  (∃ A, Trial G A ∧ 2 ≤ A.card ∧ verts A ⊆ Dset G X ∪ Bset G X) ∨
  (∃ U ∈ blocks (supported G) (Cset G X), ∃ A, Trial G A ∧ 2 ≤ A.card ∧ verts A ⊆ U)

theorem localize (v : verts G ⊆ X) : (∃ M, good G M) ↔ Regions G X := by
  rw [trials]
  constructor
  · rintro ⟨A,a⟩
    by_cases z : A.card = 0
    · exact .inl (card_eq_zero.mp z ▸ a)
    by_cases o : A.card = 1
    · obtain ⟨e,rfl⟩ := card_eq_one.mp o
      exact .inr (.inl ⟨_,a⟩)
    obtain ⟨e,i⟩ := card_pos.mp (by omega : 0 < A.card)
    obtain ⟨x,t⟩ := card_pos.mp (by rw [a.1.two _ i]; decide : 0 < e.card)
    have h := memV.mpr ⟨_,i,t⟩
    have d := deficientClosed v
    right; right
    by_cases l : x ∈ Dset G X ∪ Bset G X
    · exact .inl ⟨_,a,by omega,trialLocal v d a h l⟩
    have k : x ∈ Cset G X := mem_sdiff.mpr
      ⟨v (memV.mpr ⟨_,(mem_filter.mp (a.1.sub i)).1,t⟩),l⟩
    obtain ⟨U,j,r⟩ := blockExists (supported G) k
    exact .inr ⟨_,j,_,a,by omega,trialLocal v (closedTrans (closedRest d)
      (memBlocks.mp j).1) a h r⟩
  rintro (z|⟨_,o⟩|⟨_,a,_⟩|⟨_,_,_,a,_⟩)
  · exact ⟨_,z⟩
  · exact ⟨_,o⟩
  · exact ⟨_,a⟩
  exact ⟨_,a⟩

theorem betaViaRegions (s : Simple G) (v : verts G ⊆ X) (c : Capped G X K 1)
    (l : 2 ≤ nu G) (b : ℕ) :
    beta G (nu G - 2) ≤ b ↔ nu G = 2 ∨ nu G ≤ b ∨ (nu G - 1 ≤ b ∧
      K.card - 2*nu G ≤ 64 ∧ Regions (trim G X K) K) := by
  have u : verts (trim G X K) ⊆ K := by
    intro x i
    obtain ⟨e,t,p⟩ := memV.mp i
    obtain ⟨q,r⟩ := mem_filter.mp t
    exact by_contra fun n => disjoint_left.mp r p
      (mem_sdiff.mpr ⟨v (memV.mpr ⟨_,q,p⟩),n⟩)
  rw [betaTwoDecision l,capGood s c l,← localize u]
  have imp : (∃ M, good (trim G X K) M) → K.card - 2*nu G ≤ 64 := by
    rintro ⟨_,w⟩
    rw [← capNu s c]
    exact (cappedDeficiency c v w).1
  tauto

end General
