module
public import SpecialPockets
public import LocalPatterns

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

variable {J Y Q D : Finset V} {C : Edges V}

theorem touchInternal (p : PM G S M) (u : S ⊆ Q) : PM (touching G Q) S M := by
  refine ⟨⟨?_,p.1.two,p.1.uniq⟩,p.2⟩
  intro e i
  obtain ⟨x,t⟩ := card_pos.mp (show 0 < e.card by rw [p.1.two _ i]; decide)
  exact mem_filter.mpr ⟨p.1.sub i,not_disjoint_iff.mpr ⟨x,t,u (p.2.subset (memV.mpr ⟨_,i,t⟩))⟩⟩

theorem outsideMate (i : x ∉ Q) (e : adj (touching G Q) x y) : y ∈ Q ∧ adj G x y := by
  obtain ⟨p,t⟩ := mem_filter.mp e.2
  obtain ⟨a,u,v⟩ := not_disjoint_iff.mp t
  rcases mem_insert.mp u with rfl|b
  · contradiction
  exact ⟨mem_singleton.mp b ▸ v,e.1,p⟩

theorem jointPair (i : x ∉ Q) (j : y ∉ Q) (n : x ≠ y) :
    HasPM (touching F Q) (insert x (insert y Q)) ↔
      ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ adj F x a ∧ adj F y b ∧ HasPM F (Q \ {a,b}) := by
  have one (a) (u : a ∈ Q) : insert x (insert y Q) \ {x,a} = insert y (Q.erase a) := by
    ext; simp; grind
  have two (a b) : insert y (Q.erase a) \ {y,b} = Q \ {a,b} := by ext; simp; grind
  constructor
  · rintro ⟨M,p⟩
    obtain ⟨a,_,e,q⟩ := peelPM p (mem_insert_self _ _)
    obtain ⟨u,l⟩ := outsideMate i e
    rw [one a u] at q
    obtain ⟨b,t,f,r⟩ := peelPM q (mem_insert_self _ _)
    obtain ⟨v,k⟩ := outsideMate j f
    have d := (mem_erase.mp ((mem_insert.mp t).resolve_left f.1.symm)).1
    rw [two] at r
    exact ⟨_,u,_,v,d.symm,l,k,_,r.1.mono (filter_subset _ _),r.2⟩
  rintro ⟨a,u,b,v,d,l,k,M,p⟩
  have touch (w z) (e : adj F w z) (t : z ∈ Q) : adj (touching F Q) w z :=
    ⟨e.1,mem_filter.mpr ⟨e.2,not_disjoint_iff.mpr ⟨z,by simp,t⟩⟩⟩
  refine ⟨_,pmInsert (M := insert {y,b} M) (touch _ _ l u) (mem_insert_self _ _) (by simp [u]) ?_⟩
  rw [one _ u]
  apply pmInsert (touch _ _ k v) (mem_insert_self _ _) (by simp [v,d.symm])
  rw [two]
  exact touchInternal p sdiff_subset

theorem jointEmpty : HasPM (touching F Q) Q ↔ HasPM F Q := by
  constructor
  · rintro ⟨M,m⟩
    exact ⟨M,m.1.mono (filter_subset _ _),m.2⟩
  rintro ⟨M,m⟩
  exact ⟨_,touchInternal m (Subset.refl _)⟩

theorem pocketIsolation (f : F ⊆ G) (j : J ∈ C) (cc : C ⊆ blocks (supported G) (Cset G X))
    (cl : boundary F (J ∪ Y) = ∅)
    (block : ∀ Q ∈ specialPockets G J Y Z C B, ∀ a ∈ J, ∀ b ∈ Q, ¬adj F a b)
    (c : Connected F S) (outside : ∀ K ∈ C, Disjoint S K)
    (i : a ∈ J) (t : x ∈ S) (e : adj F a x) :
    ∀ K ∈ C, ∀ b ∈ K, ∀ z ∈ S, adj F b z → K = J := by
  obtain ⟨Q,q,_,sub,no⟩ := isolatedOwner f j cl block c outside i t e
  intro K k b l z r a
  by_contra bad
  have zv := sub r
  have inside : b ∈ J ∪ Y := by
    by_contra n
    have w := adjSym a
    exact (eq_empty_iff_forall_notMem.mp cl _) (mem_filter.mpr ⟨w.2,(pairCross w.1).mpr
      (.inl ⟨mem_union_right _ ((memBlocks.mp q).1.1 zv),n⟩)⟩)
  have dis : Disjoint J K := by
    by_contra h
    obtain ⟨m,d,v⟩ := not_disjoint_iff.mp h
    exact bad (blockEqual (memBlocks.mp (cc k)) (memBlocks.mp (cc j)) v d)
  exact disjoint_left.mp (no K k bad) l ((memBlocks.mp q).1.2 _ zv _
    ((mem_union.mp inside).resolve_left (disjoint_right.mp dis l)) ⟨a.1.symm,f (adjSym a).2⟩)

end C3
