module
public import BarrierCrash
public import ThreeChanges

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {R D Q Y : Finset V} {C P : Edges V}

theorem fullConnect (p : ThreeConnected G X) : Connected G X := by
  simpa using p.2 _ (empty_subset _) (by simp)

theorem tightSwap (t : Tight G X S) : Tight G X (X \ S) := by
  intro M m
  rw [complementBoundary m.1.two m.2.subset,t M m]

theorem brickPair (bc : Bicritical G X) (i : x ∈ X) (j : y ∈ X) (e : adj G x y) :
    ∃ M, PM G X M ∧ {x,y} ∈ M := by
  obtain ⟨M,m⟩ := bc _ i _ j e.1
  exact ⟨_,pmInsert e i j m,mem_insert_self _ _⟩

theorem tightTrack (t : Tight G X S) (m : PM G X M) (i : x ∈ S) (j : y ∉ S)
    (l : {x,y} ∈ M) : Tracks M (S.erase x) := by
  intro e a z r b v u
  obtain ⟨n,h⟩ := mem_erase.mp b
  have d : e ≠ {x,y} := by
    rintro rfl
    exact j ((mem_singleton.mp ((mem_insert.mp r).resolve_left n)) ▸ h)
  have no : e ∉ boundary M S := fun q => d (card_le_one.mp (t _ m).le e q _
    (mem_filter.mpr ⟨l,(pairCross (pairDistinct m.1 l)).mpr (.inl ⟨i,j⟩)⟩))
  exact mem_erase.mpr ⟨fun h => d (m.1.uniq a l u (h.symm ▸ mem_insert_self _ _)),
    trackOutside m.1 a no r h u⟩

theorem tightConnected (bc : Bicritical G X) (p : Connected G X) (s : S ⊆ X)
    (n : S.Nonempty) (out : (X \ S).Nonempty) (t : Tight G X S) : Connected G S := by
  have cut (D : Finset V) (c : Closed G S D) (a : D.Nonempty) : D.card % 2 = 1 := by
    obtain ⟨x,i⟩ := a
    obtain ⟨y,j⟩ := out
    obtain ⟨u,b,d,v,k,l,e⟩ := leavesSet p (s (c.1 i)) i (mem_sdiff.mp j).1
      (fun h => (mem_sdiff.mp j).2 (c.1 h))
    have h : v ∉ S := fun g => l (c.2 _ d _ g e)
    obtain ⟨M,m,w⟩ := brickPair bc b k e
    have tr := tightTrack t m (c.1 d) h w
    have r := tracksPM m.1 tr ((erase_subset _ _).trans (s.trans m.2.symm.subset))
    have cl : Closed G (S.erase u) (D.erase u) := by
      refine ⟨fun _ z => mem_erase.mpr ⟨(mem_erase.mp z).1,c.1 (mem_erase.mp z).2⟩,?_⟩
      intro a i b j l
      exact mem_erase.mpr ⟨(mem_erase.mp j).1,c.2 _ (mem_erase.mp i).2 _ (mem_erase.mp j).2 l⟩
    have count := pmEven (pmClosed r cl)
    rw [card_erase_of_mem d] at count
    have := card_pos.mpr (show D.Nonempty from ⟨_,d⟩)
    omega
  have odd := cut S ⟨Subset.refl _,fun _ _ _ j _ => j⟩ n
  refine ⟨n,?_⟩
  intro D c h
  by_contra z
  obtain ⟨x,i,j⟩ := not_subset.mp (show ¬S ⊆ D from fun a => z (Subset.antisymm c.1 a))
  have o := cut D c h
  have q := cut (S \ D) ⟨sdiff_subset,fun _ k _ l e => mem_sdiff.mpr
    ⟨l,fun a => (mem_sdiff.mp k).2 (c.2 _ a _ (mem_sdiff.mp k).1 (adjSym e))⟩⟩
    ⟨_,mem_sdiff.mpr ⟨i,j⟩⟩
  rw [card_sdiff_of_subset c.1] at q
  have := card_le_card c.1
  omega

theorem smallTight (s : S ⊆ X) (t : Tight G X S) (i : x ∈ S)
    (q : Q ∈ blocks G (S.erase x)) (ev : Q.card % 2 = 0) : Tight G X (insert x Q) := by
  have c := (memBlocks.mp q).1
  have n : x ∉ Q := fun k => notMem_erase _ _ (c.1 k)
  intro M m
  have odd := oddBoundary m (insert_subset (s i) (c.1.trans ((erase_subset _ _).trans s)))
    (by rw [card_insert_of_notMem n]; omega)
  have sub : boundary M (insert x Q) ⊆ touching M {x} ∪ boundary M S := by
    intro e a
    obtain ⟨l,b⟩ := mem_filter.mp a
    by_cases h : x ∈ e
    · exact mem_union_left _ (mem_filter.mpr ⟨l,not_disjoint_iff.mpr ⟨_,h,mem_singleton_self _⟩⟩)
    apply mem_union_right
    by_contra no
    obtain ⟨y,z,d,rfl⟩ := card_eq_two.mp (m.1.two _ l)
    have use (u v) (r : {u,v} ∈ M) (w : {u,v} ∉ boundary M S)
        (e : x ∉ ({u,v} : Finset V)) (p : u ∈ insert x Q) : v ∈ insert x Q := by
      simp at e
      have a := (mem_insert.mp p).resolve_left (Ne.symm e.1)
      have k := trackOutside m.1 r w (mem_insert_self _ _) (mem_erase.mp (c.1 a)).2
      exact mem_insert_of_mem (c.2 _ a _ (mem_erase.mpr ⟨Ne.symm e.2,k (by simp)⟩)
        ⟨pairDistinct m.1 r,m.1.sub r⟩)
    rcases (pairCross d).mp b with b|b
    · exact b.2 (use y z l no h b.1)
    exact b.2 (use z y (mateSym l) (by rwa [pair_comm]) (by rwa [pair_comm]) b.1)
  have single : (touching M {x}).card ≤ 1 := by
    apply card_le_one.mpr
    intro e a f b
    exact m.1.uniq (mem_filter.mp a).1 (mem_filter.mp b).1
      (by simpa using (mem_filter.mp a).2 : x ∈ e) (by simpa using (mem_filter.mp b).2)
  have u := (card_le_card sub).trans (card_union_le _ _)
  rw [t _ m] at u
  omega

end C3
