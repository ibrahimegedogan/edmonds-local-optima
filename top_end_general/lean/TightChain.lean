module
public import SliceBound

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z : V} {h k n : ℕ}


def Co (G : Edges V) (X e f : Finset V) := ∃ M, PM G X M ∧ e ∈ M ∧ f ∈ M

def ScoreOne (G : Edges V) (X : Finset V) (W : Edges V) :=
  ∀ e ∈ W, ∀ f ∈ W, Co G X e f → e = f

theorem tightIff (s : S ⊆ X) (o : S.card % 2 = 1) :
    Tight G X S ↔ ScoreOne G X (boundary G S) := by
  constructor
  · rintro h e p f q ⟨M,m,i,j⟩
    exact card_le_one.mp (h M m).le e (mem_filter.mpr ⟨i,(mem_filter.mp p).2⟩)
      f (mem_filter.mpr ⟨j,(mem_filter.mp q).2⟩)
  intro h M m
  have b := oddBoundary m s o
  have t : (boundary M S).card ≤ 1 := by
    apply card_le_one.mpr
    intro e p f q
    obtain ⟨i,r⟩ := mem_filter.mp p
    obtain ⟨j,u⟩ := mem_filter.mp q
    exact h _ (mem_filter.mpr ⟨m.1.sub i,r⟩) _ (mem_filter.mpr ⟨m.1.sub j,u⟩)
      ⟨_,m,i,j⟩
  omega

theorem complementVerts (m : Match G M) (sub : A ⊆ M) :
    verts (M \ A) = verts M \ verts A := by
  have d := m.separate sdiff_subset sub sdiff_disjoint
  have h := joinVerts (M \ A) A
  rw [sdiff_union_of_subset sub] at h
  ext x
  have k : x ∈ verts (M \ A) → x ∉ verts A := fun i => disjoint_left.mp d i
  rw [mem_sdiff,h,mem_union]
  tauto

theorem extendPM (A : Edges V) :
    (∃ M, PM G X M ∧ A ⊆ M) ↔ Match G A ∧ verts A ⊆ X ∧ HasPM G (X \ verts A) := by
  constructor
  · rintro ⟨M,m,s⟩
    exact ⟨m.1.part s,(vmono s).trans m.2.subset,M \ A,m.1.part sdiff_subset,
      by rw [complementVerts m.1 s,m.2]⟩
  rintro ⟨a,s,F,f,v⟩
  exact ⟨_,⟨f.merge a (by rw [v]; exact sdiff_disjoint),by
    rw [joinVerts,v,sdiff_union_of_subset s]⟩,subset_union_right⟩

theorem coQuery : Co G X e f ↔
    Match G {e,f} ∧ e ∪ f ⊆ X ∧ HasPM G (X \ (e ∪ f)) := by
  have h := extendPM (G := G) (X := X) {e,f}
  rw [show verts ({e,f} : Edges V) = e ∪ f by simp [verts]] at h
  simpa [Co,insert_subset_iff] using h

theorem crossOrInside (c : e.card = 2) (u : x ∈ e) (v : x ∈ S) : e ⊆ S ∨ crosses S e := by
  by_cases a : e ⊆ S
  · exact .inl a
  have h := card_lt_card (show e ∩ S ⊂ e from
    ⟨inter_subset_left,fun t => a (t.trans inter_subset_right)⟩)
  have := card_pos.mpr (show (e ∩ S).Nonempty from ⟨_,mem_inter.mpr ⟨u,v⟩⟩)
  exact .inr (by unfold crosses; omega)

theorem crossesOutside (c : e.card = 2) (k : crosses S e) : ¬e ⊆ S := by
  intro s
  unfold crosses at k
  rw [inter_eq_left.mpr s,c] at k
  contradiction

theorem interiorVerts (t : Tight G X S) (p : PM G X F) (s : S ⊆ X)
    (a : e ∈ F) (c : crosses S e) : verts (inside F S) = S \ e := by
  ext x
  constructor
  · intro j
    obtain ⟨f,i,l⟩ := memV.mp j
    obtain ⟨k,r⟩ := mem_filter.mp i
    exact mem_sdiff.mpr ⟨r l,fun b => crossesOutside (p.1.two _ a) c
      ((p.1.uniq k a l b) ▸ r)⟩
  intro j
  obtain ⟨u,v⟩ := mem_sdiff.mp j
  have xv : x ∈ verts F := by rw [p.2]; exact s u
  obtain ⟨f,i,l⟩ := memV.mp xv
  refine memV.mpr ⟨f,mem_filter.mpr ⟨i,?_⟩,l⟩
  rcases crossOrInside (p.1.two _ i) l u with d|d
  · exact d
  have eq := card_le_one.mp (t _ p).le f (mem_filter.mpr ⟨i,d⟩) e (mem_filter.mpr ⟨a,c⟩)
  exact (v (eq ▸ l)).elim

theorem splice (t : Tight G X S) (s : S ⊆ X) (p : PM G X F) (q : PM G X M)
    (a : e ∈ F) (b : e ∈ M) (c : crosses S e) :
    PM G X ((M \ inside M S) ∪ inside F S) := by
  have i := interiorVerts t p s a c
  have j := interiorVerts t q s b c
  have r : inside M S ⊆ M := filter_subset _ _
  have v := complementVerts q.1 r
  rw [q.2,j] at v
  exact ⟨(q.1.part sdiff_subset).merge (p.1.part (filter_subset _ _))
    (by rw [v,i]; exact sdiff_disjoint),by
      rw [joinVerts,v,i,sdiff_union_of_subset (sdiff_subset.trans s)]⟩

def marks (G : Edges V) (X S : Finset V) (A : Edges V) :=
  (boundary G S).filter fun e => ∃ f ∈ A, Co G X e f

def signals (G : Edges V) (X : Finset V) (A : Edges V) (e : Finset V) :=
  ∃ f ∈ A, Co G X e f

theorem transfer (t : Tight G X S) (s : S ⊆ X) (r : verts A ⊆ S) (ext : ¬e ⊆ S) :
    signals G X A e ↔ signals G X (marks G X S A) e := by
  constructor
  · rintro ⟨f,i,F,p,a,b⟩
    obtain ⟨d,j⟩ := card_pos.mp (by rw [t F p]; decide : 0 < (boundary F S).card)
    obtain ⟨k,c⟩ := mem_filter.mp j
    exact ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨p.1.sub k,c⟩,f,i,F,p,k,b⟩,F,p,a,k⟩
  rintro ⟨d,j,M,q,b,h⟩
  obtain ⟨u,f,i,F,p,k,l⟩ := mem_filter.mp j
  have m := splice t s p q k h (mem_filter.mp u).2
  exact ⟨f,i,_,m,mem_union_left _ (mem_sdiff.mpr
    ⟨b,fun x => ext (mem_filter.mp x).2⟩),mem_union_right _
    (mem_filter.mpr ⟨l,fun _ v => r (memV.mpr ⟨_,i,v⟩)⟩)⟩


theorem coSym (c : Co G X e f) : Co G X f e := by
  obtain ⟨F,p,j,i⟩ := c
  exact ⟨F,p,i,j⟩

def Accept (G : Edges V) (X : Finset V) (state B : Edges V) :=
  ScoreOne G X B ∧ ∀ e ∈ B, ¬signals G X state e

theorem stepIff (t : Tight G X S) (s : S ⊆ X) (r : verts A ⊆ S)
    (ok : ScoreOne G X A) (out : ∀ e ∈ B, ¬e ⊆ S) :
    ScoreOne G X (A ∪ B) ↔ Accept G X (marks G X S A) B := by
  constructor
  · intro w
    refine ⟨fun e i f j => w e (mem_union_right _ i) f (mem_union_right _ j),?_⟩
    intro e i l
    obtain ⟨f,j,c⟩ := (transfer t s r (out e i)).mpr l
    have eq := w _ (mem_union_right _ i) _ (mem_union_left _ j) c
    exact out e i (fun _ v => r (memV.mpr ⟨_,j,eq ▸ v⟩))
  rintro ⟨k,u⟩ e i f j c
  rcases mem_union.mp i with i|i <;> rcases mem_union.mp j with j|j
  · exact ok _ i _ j c
  · exact (u _ j ((transfer t s r (out f j)).mp ⟨_,i,coSym c⟩)).elim
  · exact (u _ i ((transfer t s r (out e i)).mp ⟨_,j,c⟩)).elim
  exact k _ i _ j c

theorem unionMark : e ∈ marks G X S (A ∪ B) ↔
    e ∈ boundary G S ∧ (signals G X A e ∨ signals G X B e) := by
  simp only [marks,signals,mem_filter,mem_union]
  grind

theorem propagate (t : Tight G X S) (s : S ⊆ X) (r : verts A ⊆ S) (u : S ⊆ T)
    (simple : Simple G) (B : Edges V) :
    marks G X T (A ∪ B) = marks G X T (marks G X S A ∪ B) := by
  ext e
  rw [unionMark,unionMark]
  by_cases j : e ∈ boundary G T
  · obtain ⟨k,a⟩ := mem_filter.mp j
    rw [transfer t s r (fun l => crossesOutside (simple e k) a (l.trans u))]
  simp [j]

theorem finalEmpty (G : Edges V) (X : Finset V) (W : Edges V) : marks G X X W = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e i
  obtain ⟨j,_,_,M,m,l,_⟩ := mem_filter.mp i
  exact crossesOutside (m.1.two _ l) (mem_filter.mp j).2
    (fun _ a => m.2.subset (memV.mpr ⟨_,l,a⟩))

def gain (w : Finset V → ℕ) (A : Edges V) := ∑ e ∈ A, w e

theorem retainBest {C : Edges V} {w : Finset V → ℕ}
    (t : Tight G X S) (s : S ⊆ X) (u : S ⊆ T) (simple : Simple G)
    (ra : verts A ⊆ S) (rc : verts C ⊆ S) (ok : ScoreOne G X C)
    (same : marks G X S A = marks G X S C) (high : gain w A ≤ gain w C)
    (out : ∀ e ∈ B, ¬e ⊆ S) (valid : ScoreOne G X (A ∪ B)) :
    ScoreOne G X (C ∪ B) ∧ marks G X T (A ∪ B) = marks G X T (C ∪ B) ∧
    gain w (A ∪ B) ≤ gain w (C ∪ B) := by
  have start : ScoreOne G X A := fun _ i _ j =>
    valid _ (mem_union_left _ i) _ (mem_union_left _ j)
  have h := (stepIff t s ra start out).mp valid
  rw [same] at h
  refine ⟨(stepIff t s rc ok out).mpr h,?_,?_⟩
  · rw [propagate t s ra u simple,propagate t s rc u simple,same]
  have dis (M : Edges V) (r : verts M ⊆ S) : Disjoint M B :=
    disjoint_left.mpr fun e i j => out e j (fun _ k => r (memV.mpr ⟨_,i,k⟩))
  unfold gain
  rw [sum_union (dis _ ra),sum_union (dis _ rc)]
  exact Nat.add_le_add_right high _

theorem interfaceBound (simple : Simple G) (l : U.card ≤ 4) (r : T.card ≤ 4)
    (touch : ∀ e ∈ boundary G S, ∃ a ∈ U, ∃ b ∈ T, a ∈ e ∧ b ∈ e ∧ a ≠ b) :
    (boundary G S).card ≤ 16 := by
  have sub : boundary G S ⊆ (U ×ˢ T).image (fun p => ({p.1,p.2} : Finset V)) := by
    intro e i
    obtain ⟨a,j,b,k,p,q,d⟩ := touch e i
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨j,k⟩,
      eq_of_subset_of_card_le (by simp [insert_subset_iff,p,q])
        (by change e.card ≤ ({a,b} : Finset V).card
            rw [simple _ (mem_filter.mp i).1,card_pair d])⟩
  apply (card_le_card sub).trans
  apply card_image_le.trans
  rw [card_product]
  exact Nat.mul_le_mul l r

end General
