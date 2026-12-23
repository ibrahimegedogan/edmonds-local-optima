module
public import Rims
public import VectorBounds

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {w zt : Finset V → ℚ} {pot : V → ℚ} {r : ℚ}
  {s t : Finset V → ℚ}

variable {C D : Edges V} {P Q : Finset V}

def Landscape (G M F L : Edges V) (X : Finset V) (x y : V) (pot : V → ℚ)
    (zt : Finset V → ℚ) (h : ℕ) :=
  PM G (X \ {x,y}) M ∧ x ∈ X ∧ y ∈ X ∧ x ≠ y ∧
  Reduced X L x ∧ Dual G X L (pmVec M) pot zt ∧ tau X L pot zt ≤ h ∧
  (∀ S, ¬ Split G M X S) ∧ PM G X F ∧ (∀ S ∈ L, (boundary F S).card = 1) ∧
  HighBranch G L X pot zt h ∧ 2*B₀ h < X.card

def between (D : Edges V) (P Q : Finset V) := D.filter fun S => P ⊂ S ∧ S ⊂ Q

theorem deepInfo (g : Landscape G M F L X x y pot zt h) (q : S ∈ deepCuts L M X h) :
    S ∈ L ∧ S ⊆ X ∧ y ∈ S ∧ x ∉ S ∧ S.card % 2 = 1 ∧ boundary M S = ∅ ∧
      Rim L X pot zt h S ∧ Rim L X pot zt h (X \ S) ∧ zt S ≤ h/2 := by
  obtain ⟨m,i,j,n,l,d,v,ns,_,_,hb,_⟩ := g
  obtain ⟨a,b,c⟩ := mem_filter.mp q
  obtain ⟨u,k⟩ := mem_filter.mp a
  obtain ⟨s,o,p⟩ := d.1 S u
  refine ⟨u,s,zeroChain m i j n l (fun _ r => ⟨(d.1 _ r).1,(d.1 _ r).2.1⟩) _ a,
    (l.2 S u).1,o,k,⟨⟨S,u,.inl rfl⟩,_,rimIn l i u,deepLow l.1 d hb u b.le c.le le_rfl p⟩,
    ⟨⟨S,u,.inr rfl⟩,_,rimOut l d u,?_⟩,closedMass d v l ns a⟩
  apply lowCongr (deepLow l.1 d hb u b.le c.le p le_rfl)
  intro T t
  by_cases e : S = T
  · subst T; simp [along,nodePoint]
  simp [along,e]

theorem orderedDeep (g : Landscape G M F L X x y pot zt h)
    (p : S ∈ deepCuts L M X h) (q : T ∈ deepCuts L M X h) : S ⊆ T ∨ T ⊆ S := by
  have a := deepInfo g p
  have b := deepInfo g q
  have l := g.2.2.2.2.1.1
  exact (l _ a.1 _ b.1).imp_right fun u => u.resolve_right
    (fun d => disjoint_left.mp d a.2.2.1 b.2.2.1)

theorem labelEstimate (m : PM G (X \ {x,y}) M) (Y : Finset V) (h : ℕ)
    (s : Y ⊆ X) (b : (Y ∩ verts C).card ≤ 2*B₀ h)
    (count : (M \ removed M C).card ≤ 13*h + 3*B₀ h*h) : Y.card ≤ width h := by
  have sub : Y \ verts C ⊆ verts (M \ removed M C) ∪ ({x,y} : Finset V) := by
    intro z i
    obtain ⟨j,n⟩ := mem_sdiff.mp i
    by_cases a : z ∈ ({x,y} : Finset V)
    · exact mem_union_right _ a
    obtain ⟨e,q,v⟩ := memV.mp (m.2.symm.subset (mem_sdiff.mpr ⟨s j,a⟩))
    refine mem_union_left _ (memV.mpr ⟨e,mem_sdiff.mpr ⟨q,?_⟩,v⟩)
    intro k
    obtain ⟨U,u,r⟩ := mem_biUnion.mp k
    exact n (memV.mpr ⟨_,u,(mem_filter.mp r).2 v⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [(m.1.part sdiff_subset).count] at le
  have a := card_insert_le x ({y} : Finset V)
  rw [card_singleton] at a
  have := card_sdiff_add_card_inter Y (verts C)
  unfold width
  nlinarith

theorem intervalBounded (g : Landscape G M F L X x y pot zt h)
    (left : P = ∅ ∨ P ∈ deepCuts L M X h) (right : Q = X ∨ Q ∈ deepCuts L M X h)
    (mass : (∑ S ∈ between (deepCuts L M X h) P Q, zt S) ≤ 6*h) :
    (Q \ P).card ≤ width h := by
  have g' := g
  obtain ⟨m,i,j,n,l,d,v,ns,f,one,hb,big⟩ := g'
  have qx : Q ⊆ X := right.elim (fun e => e.subset) (fun a => (deepInfo g a).2.1)
  obtain ⟨S,_,bs,s,ts,ls⟩ := trimEnd l d hb big i
  obtain ⟨T,_,bt,t,tt,lt⟩ := trimEnd l d hb big j
  let D : Edges V := {S,T,P,X \ Q}
  let C := outermost D
  have vc : verts C = verts D := maximalVertices D
  have sub (z) (zv : z ∈ Q \ P) (k : z ∈ verts D) : z ∈ S ∪ T := by
    obtain ⟨U,w,u⟩ := memV.mp k
    simp only [D,mem_insert,mem_singleton] at w
    simp only [mem_sdiff] at zv
    simp only [mem_union]; grind
  have cap : ((Q \ P) ∩ verts C).card ≤ 2*B₀ h := by
    rw [vc]
    have le : (Q \ P) ∩ verts D ⊆ S ∪ T :=
      fun _ a => sub _ (mem_inter.mp a).1 (mem_inter.mp a).2
    exact (card_le_card le).trans ((card_union_le _ _).trans (by omega))
  by_cases empty : Q \ P ⊆ verts C
  · rw [inter_eq_left.mpr empty] at cap
    unfold width; nlinarith
  obtain ⟨a,u,k⟩ := not_subset.mp empty
  have p := mem_sdiff.mpr ⟨qx (mem_sdiff.mp u).1,k⟩
  have rim (R) (r : R ∈ D) (ne : R.Nonempty) : Rim L X pot zt h R := by
    simp only [D,mem_insert,mem_singleton] at r
    rcases r with rfl|rfl|rfl|rfl
    · exact trimRim l d i ts ls ne
    · exact trimRim l d i tt lt ne
    · rcases left with eq|b
      · simp [eq] at ne
      exact (deepInfo g b).2.2.2.2.2.2.1
    rcases right with eq|b
    · simp [eq] at ne
    exact (deepInfo g b).2.2.2.2.2.2.2.1
  have cl (R) (r : R = ∅ ∨ R ∈ deepCuts L M X h) : boundary M R = ∅ := by
    rcases r with rfl|b
    · exact emptyBoundary M
    exact (deepInfo g b).2.2.2.2.2.1
  have cr : boundary M (X \ Q) = ∅ := by
    rw [complementBoundary m.1.two (m.2.subset.trans sdiff_subset)]
    rcases right with rfl|b
    · exact fullBoundary m.1.two (m.2.subset.trans sdiff_subset)
    exact cl _ (.inr b)
  obtain ⟨cnt,ex⟩ := fourBounds (C := C) m.1 bs bt (cl _ left) cr (filter_subset _ _)
  have atU (U) (q : U ∈ C) := rim U (mem_filter.mp q).1 (mem_filter.mp q).2.1
  have keep (b) (r : b ∈ ({x,y} : Finset V)) (no : b ∉ verts C) : IsLow L pot zt h X (label zt b) := by
    rw [vc] at no
    rcases mem_insert.mp r with rfl|r
    · rcases ts with ⟨_,eq⟩|⟨q,_⟩
      · exact eq ▸ ls
      exact (no (memV.mpr ⟨S,by simp [D],q⟩)).elim
    rw [mem_singleton.mp r] at no ⊢
    rcases tt with ⟨_,eq⟩|⟨q,_⟩
    · exact eq ▸ lt
    exact (no (memV.mpr ⟨T,by simp [D],q⟩)).elim
  have count := clippedCount m i j n l d v ns f (C := C) (fun U q => by
    obtain ⟨s,w⟩ := rimCross d one f (atU U q).1
    exact ⟨s,w,(atU U q).2⟩) (maximalApart l.1 d (fun U r b => (rim U r b).1)
      (by rw [← vc]; exact p : a ∈ X \ verts D)) p cnt ex keep
  have sub' : deepCuts L M X h \ branchUnion L X C ⊆ between (deepCuts L M X h) P Q := by
    intro R r
    obtain ⟨q,b⟩ := mem_sdiff.mp r
    obtain ⟨w,_,yr,xr,_⟩ := deepInfo g q
    have out : ¬ R ⊆ P := by
      intro z
      obtain ⟨U,u,s⟩ := maximalCover (D := D) (U := P) (by simp [D]) (z yr)
      exact b (mem_biUnion.mpr ⟨_,u,mem_filter.mpr ⟨w,.inl (z.trans s)⟩⟩)
    have out' : ¬ Q ⊆ R := by
      intro z
      obtain ⟨U,u,s⟩ := maximalCover (D := D) (U := X \ Q) (by simp [D])
        (mem_sdiff.mpr ⟨i,fun t => xr (z t)⟩)
      exact b (mem_biUnion.mpr ⟨_,u,mem_filter.mpr ⟨w,.inr
        ((sdiff_subset_sdiff (Subset.refl _) z).trans s)⟩⟩)
    exact mem_filter.mpr ⟨q,⟨left.elim (fun e => e ▸ empty_subset _)
      (fun k => (orderedDeep g k q).resolve_right out),out⟩,
      ⟨right.elim (fun e => e.symm ▸ (deepInfo g q).2.1)
        (fun k => (orderedDeep g q k).resolve_right out'),out'⟩⟩
  have a' := (sum_le_sum_of_subset_of_nonneg sub' (f := zt)
    (fun R r _ => (d.1 _ (deepInfo g (mem_filter.mp r).1).1).2.2)).trans mass
  apply labelEstimate m _ h (sdiff_subset.trans qx) cap
  have target : ((M \ removed M C).card : ℚ) ≤ 13*h + 3*(B₀ h : ℚ)*h := by
    linarith only [count,a']
  exact_mod_cast target

end C3
