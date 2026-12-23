module
public import Guards

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

theorem foldBound (g : Simple G) (s : S ⊆ X) (t : Tight G X S) (n : a ∉ S)
    (p : HasPM G X) (ok : Score G X M h) :
    Score (foldGraph G X S a) (insert a S) (inside M S) h := by
  intro F m
  obtain ⟨d,k,h⟩ := memV.mp (show a ∈ verts F by rw [m.2]; simp)
  have u := unproject (localSimple g X S) n m k h
  obtain ⟨b,v,rfl⟩ := mem_image.mp (m.1.sub k)
  have c := (incidentCross (localSimple g X S) v).resolve_left (fun q => by
    rw [General.project,ite_eq_left q] at h; exact n (q h))
  have w : b ∈ Hgraph G X := (mem_union.mp (mem_filter.mp v).1).resolve_left
    fun o => crossesOutside (g _ (mem_filter.mp o).1) c (mem_filter.mp o).2
  obtain ⟨P,q,bp⟩ := (mem_filter.mp w).2
  rw [projectDelete (localSimple g X S) (mem_filter.mpr ⟨(mem_filter.mp v).1,c⟩) n] at u
  have pm := replaceInterior t s (maxPM q p) bp c ⟨u.1.mono (localSub _ _ _),u.2⟩
  have keep (e) (i : e ∈ inside M S) (l : e ∈ F) : e ∈ F.erase (General.project S a b) :=
    mem_erase.mpr ⟨fun eq => n ((mem_filter.mp i).2 (eq.symm ▸ h)),l⟩
  refine (card_le_card ?_).trans (ok _ pm)
  intro e i
  obtain ⟨l,j⟩ := mem_inter.mp i
  exact mem_inter.mpr ⟨mem_union_right _ (keep e j l),(mem_filter.mp j).1⟩

theorem liftFence (g : Simple G) (m : Match G M) (sp : Split G M X S)
    (i : x ∈ S) (n : y ∉ S) (j : y ∈ X)
    (f : Fence (foldGraph G X S y) (inside M S) (insert y S) x y U) :
    Fence G M X x y (U ∩ S) := by
  rcases f with rfl|rfl|⟨t,a,b⟩
  · exact .inl (by simp)
  · rw [inter_eq_right.mpr (subset_insert _ _)]
    exact .inr (.inr ⟨sp,i,n⟩)
  obtain ⟨sub,v⟩ := liftSplit g m sp n j t b
  rw [inter_eq_left.mpr sub]
  exact .inr (.inr ⟨v,a,b⟩)

theorem liftGuard (g : Simple G) (p : Elementary G X) (m : Match G M) (sp : Split G M X S)
    (i : x ∈ S) (n : y ∉ S) (j : y ∈ X)
    (q : Guarded (foldGraph G X S y) (inside M S) (insert y S) x y h U) :
    Guarded G M X x y h (U ∩ S) := by
  obtain ⟨⟨s,a,b,o,c⟩,A,B,l,r,d,e,k⟩ := q
  have sub : U ⊆ S := fun _ u => (mem_insert.mp (s u)).resolve_left fun t => b (t ▸ u)
  rw [inter_eq_left.mpr sub]
  refine ⟨⟨sub.trans sp.1,a,b,o,?_⟩,A ∩ S,B ∩ S,liftFence g m sp i n j l,
    liftFence g m sp i n j r,inter_subset_left.trans d,subset_inter e sub,?_⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro f w
    obtain ⟨z,v,t,u,q,rfl⟩ := crossPairIn m.two w
    have ts : t ∈ S := by
      by_contra no
      exact (eq_empty_iff_forall_notMem.mp sp.2.2.2.2.2 _) (mem_filter.mpr
        ⟨q.2,(pairCross q.1).mpr (.inl ⟨sub v,no⟩)⟩)
    exact (eq_empty_iff_forall_notMem.mp c _) (mem_filter.mpr
      ⟨mem_filter.mpr ⟨q.2,by simp [insert_subset_iff,sub v,ts]⟩,(mem_filter.mp w).2⟩)
  refine (card_le_card ?_).trans k
  intro f w
  obtain ⟨z,v,t,_,q,rfl⟩ := crossPairIn (allowedData G X).1 (mem_filter.mp w).1
  have sub' := (mem_filter.mp w).2
  have ts := (mem_inter.mp (mem_sdiff.mp (sub' (show t ∈ ({z,t} : Finset V) by simp))).1).2
  have al := foldAllowed g sp.1 sp.2.2.2.2.1 n p.1 (sub v) q
  rw [ite_eq_left ts] at al
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨al.2,(mem_filter.mp (mem_filter.mp w).1).2⟩,
    sub'.trans (by intro u; simp; grind)⟩

theorem liftChain (g : Simple G) (p : Elementary G X) (m : Match G M) (sp : Split G M X S)
    (i : x ∈ S) (n : y ∉ S) (j : y ∈ X)
    (q : Chain (Guarded (foldGraph G X S y) (inside M S) (insert y S) x y h) k U T) :
    Chain (Guarded G M X x y h) k (U ∩ S) (T ∩ S) :=
  chainMap (fun A => A ∩ S) (fun _ _ l => inter_subset_inter l (Subset.refl _))
    (fun _ _ => card_le_card (by intro z; simp; grind))
    (fun _ => liftGuard g p m sp i n j) q

def SplitFreeCase (V : Type) (h : ℕ) :=
  ∀ (G : Edges V) X x y M, Simple G → verts G ⊆ X → Elementary G X →
    x ∈ X → y ∈ X → x ≠ y → PM G (X \ {x,y}) M → Score G X M h →
    (∀ S, ¬Split G M X S) → Chain (Guarded G M X x y h) (width h) ∅ X

theorem restore (base : SplitFreeCase V h) (g : Simple G) (v : verts G ⊆ X) (p : Elementary G X)
    (i : x ∈ X) (j : y ∈ X) (n : x ≠ y) (m : PM G (X \ {x,y}) M) (ok : Score G X M h) :
    Chain (Guarded G M X x y h) (width h) ∅ X := by
  induction hx : X.card using Nat.strong_induction_on generalizing G X x y M with
  | ind k ih =>
    by_cases none : ∀ S, ¬Split G M X S
    · exact base G X x y M g v p i j n m ok none
    push Not at none
    obtain ⟨S,c⟩ := none
    have oriented : ∃ U, Split G M X U ∧ x ∈ U ∧ y ∉ U := by
      rcases (pairCross n).mp (splitSeparates m i j n c.1 c.2.1 c.2.2.2.2.2) with l|l
      · exact ⟨_,c,l⟩
      exact ⟨_,otherShore m i j n c,mem_sdiff.mpr ⟨i,l.2⟩,by simp [l.1]⟩
    obtain ⟨U,sp,a,b⟩ := oriented
    have half (S : Finset V) (x y : V) (cut : Split G M X S) (t : x ∈ S) (u : y ∉ S)
        (j : y ∈ X) (m : PM G (X \ {x,y}) M) : Chain (Guarded G M X x y h) (width h) ∅ S := by
      have sz := cut.2.2.2.1
      rw [card_sdiff_of_subset cut.1] at sz
      have lt : (insert y S).card < k := by rw [card_insert_of_notMem u]; omega
      have l := cut.2.2.2.2.1
      have pm : PM (foldGraph G X S y) ((insert y S) \ {x,y}) (inside M S) := by
        have r := witnessInterior m cut.1 u cut.2.2.2.2.2
        exact ⟨⟨(filter_subset_filter _ m.1.sub).trans (foldInside g X),r.1.two,r.1.uniq⟩,
          by rw [r.2]; ext; simp; grind⟩
      have r := ih _ lt (contractSimple (localSimple g X S) u) (contractAll _ S y)
        (foldElementary g cut.1 l u p) (mem_insert_of_mem t) (mem_insert_self _ _)
        (fun e => u (e ▸ t)) pm (foldBound g cut.1 l u p.1 ok) rfl
      have z := liftChain g p m.1 cut t u j r
      rw [empty_inter,inter_eq_right.mpr (subset_insert _ _)] at z
      exact z
    have z := half (X \ U) y x (otherShore m i j n sp) (mem_sdiff.mpr ⟨j,b⟩)
      (by simp [a]) i (by rw [pair_comm]; exact m)
    have w := reverseChain p.1 m i j n z
    rw [show X \ (X \ U) = U by ext; simp; have := sp.1; grind,sdiff_empty] at w
    exact concat (splitGuard sp a b h) (half U x y sp a b j m) w




theorem restoreWidth (base : SplitFreeCase V h) (g : Simple G) (v : verts G ⊆ X)
    (p : Elementary G X) (i : x ∈ X) (j : y ∈ X) (n : x ≠ y)
    (m : PM G (X \ {x,y}) M) (ok : Score G X M h) :
    Chain (BoundedShore G M X x y h) (width h) ∅ X :=
  chainMap id (fun _ _ u => u) (fun _ _ => le_rfl)
    (fun _ => guardWidth p.1 m i j n ok) (restore base g v p i j n m ok)

theorem splitFreeOne (V : Type) : SplitFreeCase V 1 := by
  intro G X x y M g v p i j n m ok ns
  have a := sharpSlice g v p i j n m (scoreIff.mpr ok) ns
  apply jump (empty_subset _)
  rw [sdiff_empty]
  exact a.trans (by decide)

theorem chainAtOne (g : Simple G) (v : verts G ⊆ X) (p : Elementary G X)
    (i : x ∈ X) (j : y ∈ X) (n : x ≠ y) (m : PM G (X \ {x,y}) M) (ok : Score G X M 1) :
    Chain (BoundedShore G M X x y 1) (width 1) ∅ X :=
  restoreWidth (splitFreeOne V) g v p i j n m ok

end C3
