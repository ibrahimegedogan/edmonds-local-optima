module
public import DenseFamily

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {R D Q Y : Finset V} {C P : Edges V}

theorem leavesSet (c : Connected G X) (i : x ∈ X) (a : x ∈ U) (j : y ∈ X) (b : y ∉ U) :
    ∃ u ∈ X, u ∈ U ∧ ∃ v ∈ X, v ∉ U ∧ adj G u v := by
  by_contra! no
  have h : X ∩ U = X := c.2 _ ⟨inter_subset_left,fun u t v s e =>
    mem_inter.mpr ⟨s,by by_contra n; exact no u (mem_inter.mp t).1 (mem_inter.mp t).2 v s n e⟩⟩
    ⟨x,mem_inter.mpr ⟨i,a⟩⟩
  exact b (mem_inter.mp (h.symm.subset j)).2

theorem tracksOther (m : PM G X M) (t : Tracks M S) : Tracks M (X \ S) := by
  intro e i x j k y l
  exact mem_sdiff.mpr ⟨m.2.subset (memV.mpr ⟨_,i,l⟩),fun h => (mem_sdiff.mp k).2 (t e i _ l h j)⟩

theorem contactParity (p : HasPM G X) (w : DenseFamily G X R C)
    (no : ∀ M, PM G X M → Tracks M S) (q : Q ∈ C)
    (i : x ∈ R) (j : y ∈ Q) (e : adj G x y) (a : x ∈ S) :
    (S ∩ Q).card % 2 = 1 := by
  obtain ⟨M,m,l,F,f,h⟩ := denseContact p w i q j e
  have z := no M m
  have t : y ∈ S := z _ l _ (mem_insert_self _ _) a (by simp)
  have b : Tracks F (S ∩ Q.erase y) := by
    intro e k u r d v s
    exact mem_inter.mpr ⟨z _ (f k) _ r (mem_inter.mp d).1 s,h.2.subset (memV.mpr ⟨_,k,s⟩)⟩
  have r := pmEven (show HasPM G (S ∩ Q.erase y) from
    ⟨_,tracksPM h.1 b (inter_subset_right.trans h.2.symm.subset)⟩)
  have u := card_pos.mpr (show (S ∩ Q).Nonempty from ⟨_,mem_inter.mpr ⟨t,j⟩⟩)
  rw [show S ∩ Q.erase y = (S ∩ Q).erase y by ext; simp; tauto,
    card_erase_of_mem (mem_inter.mpr ⟨t,j⟩)] at r
  omega

theorem hitFromShore (p : HasPM G X) (w : DenseFamily G X R C) (s : S ⊆ X)
    (c : Connected G S) (no : ∀ M, PM G X M → Tracks M S)
    (i : x ∈ S) (n : x ∉ verts C) (q : Q ∈ C) (j : y ∈ S) (t : y ∈ Q) :
    (S ∩ Q).card % 2 = 1 ∧ ∃ r ∈ R, r ∈ S := by
  obtain ⟨u,b,d,v,a,l,e⟩ := leavesSet c j t i (fun h => n (memV.mpr ⟨_,q,h⟩))
  have r : v ∈ R := by
    by_contra z
    exact l ((oddClosed (w.1.2.1 q)).2 _ d _ (mem_sdiff.mpr ⟨s a,z⟩) e)
  exact ⟨contactParity p w no q r d (adjSym e) a,_,r,a⟩

theorem touchParity (p : HasPM G X) (w : DenseFamily G X R C)
    (no : ∀ M, PM G X M → Tracks M S) (q : Q ∈ touches G C (R ∩ S)) :
    (S ∩ Q).card % 2 = 1 := by
  obtain ⟨l,x,i,y,j,e⟩ := mem_filter.mp q
  exact contactParity p w no l (mem_inter.mp i).1 j e (mem_inter.mp i).2

theorem parityClash (w : DenseFamily G X R C) (q : Q ∈ C)
    (a : (S ∩ Q).card % 2 = 1) (b : ((X \ S) ∩ Q).card % 2 = 1) : False := by
  have h := w.1.2.1 q
  have t := (mem_filter.mp h).2
  have sub := (oddClosed h).1.trans sdiff_subset
  rw [show (X \ S) ∩ Q = Q \ S by ext; simp; grind] at b
  have := card_sdiff_add_card_inter Q S
  rw [inter_comm] at this
  omega

theorem unsplitRows (p : HasPM G X) (w : DenseFamily G X R C)
    (no : ∀ M, PM G X M → Tracks M S) : R ⊆ S ∨ R ⊆ X \ S := by
  by_contra! bad
  obtain ⟨a,i,h⟩ := not_subset.mp bad.1
  obtain ⟨b,j,k⟩ := not_subset.mp bad.2
  have l : b ∈ S := by by_contra z; exact k (mem_sdiff.mpr ⟨w.1.1 j,z⟩)
  have m := mem_sdiff.mpr ⟨w.1.1 i,h⟩
  have t := w.2 (R ∩ S) ⟨inter_subset_left,fun r => h (mem_inter.mp (r i)).2⟩
    ⟨_,mem_inter.mpr ⟨j,l⟩⟩
  have u := w.2 (R ∩ (X \ S)) ⟨inter_subset_left,fun r => k (mem_inter.mp (r j)).2⟩
    ⟨_,mem_inter.mpr ⟨i,m⟩⟩
  have d : Disjoint (touches G C (R ∩ S)) (touches G C (R ∩ (X \ S))) := by
    apply disjoint_left.mpr
    intro Q x y
    exact parityClash w (mem_filter.mp x).1 (touchParity p w no x)
      (touchParity p w (fun _ r => tracksOther r (no _ r)) y)
  have z := card_le_card (union_subset
    (show touches G C (R ∩ S) ⊆ C from filter_subset _ _)
    (show touches G C (R ∩ (X \ S)) ⊆ C from filter_subset _ _))
  rw [card_union_of_disjoint d,w.1.2.2.1] at z
  have sub := w.1.1
  have eq : (R ∩ (X \ S)).card = (R \ S).card := by congr 1; ext; simp; grind
  rw [eq] at u
  have := card_sdiff_add_card_inter R S
  omega

theorem shoreFamily (p : HasPM G X) (s : S ⊆ X)
    (c : Connected G S) (d : Connected G (X \ S))
    (i : x ∈ S) (j : y ∈ X \ S) (e : adj G x y)
    (no : ∀ M, PM G X M → Tracks M S) :
    ∃ R C, BarrierFamily G X R C ∧ (R ∪ verts C ⊆ S ∨ R ∪ verts C ⊆ X \ S) := by
  have bad : ¬HasPM G (X \ {x,y}) := by
    rintro ⟨M,m⟩
    have r := pmInsert e (s i) (mem_sdiff.mp j).1 m
    exact (mem_sdiff.mp j).2 (no _ r _ (mem_insert_self _ _) _ (mem_insert_self _ _) i (by simp))
  obtain ⟨B,P,b,h,k⟩ := seedFamily p (s i) bad
  obtain ⟨R,C,w,u⟩ := familyDense p b
  have a := denseSet w.1
  refine ⟨R,C,w.1,?_⟩
  rcases unsplitRows p w no with l|l
  · left
    apply union_subset l
    intro z t
    by_contra n
    obtain ⟨Q,q,r⟩ := memV.mp t
    obtain ⟨_,v,m,g⟩ := hitFromShore p w sdiff_subset d
      (fun _ f => tracksOther f (no _ f)) j (fun b => k (vmono u b)) q
      (mem_sdiff.mpr ⟨(mem_sdiff.mp (a.1 t)).1,n⟩) r
    exact (mem_sdiff.mp g).2 (l m)
  right
  apply union_subset l
  intro z t
  refine mem_sdiff.mpr ⟨(mem_sdiff.mp (a.1 t)).1,?_⟩
  intro zS
  obtain ⟨Q,q,r⟩ := memV.mp t
  obtain ⟨_,v,m,g⟩ := hitFromShore p w s c no i (fun b => h (vmono u b)) q zS r
  exact (mem_sdiff.mp (l m)).2 g

end C3
