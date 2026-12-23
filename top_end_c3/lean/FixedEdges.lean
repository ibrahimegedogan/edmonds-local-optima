module
public import Cells

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {J Y Q D : Finset V} {C P : Edges V}
variable {O R I : Finset V} {Dg N Yg : Finset V → Edges V} {Uj Rj : Finset V → Finset V}

def activeFoot (G M C : Edges V) (Yj : Finset V → Finset V) (J : Finset V) :=
  foot J (clearPockets G M J (Yj J) C)

def locked (G M C : Edges V) (Yj : Finset V → Finset V) :=
  fixedPaid G M C ∪ C.biUnion (fun J => boundary M (activeFoot G M C Yj J))

theorem lockSub (G M C : Edges V) (Yj : Finset V → Finset V) : locked G M C Yj ⊆ M := by
  intro e i
  rcases mem_union.mp i with a|a
  · exact (mem_inter.mp (mem_filter.mp a).1).1
  obtain ⟨_,_,t⟩ := mem_biUnion.mp a
  exact (mem_filter.mp t).1

theorem footAvoid (c : C ⊆ ordinary G X) (j : J ∈ C) (k : K ∈ C) (n : J ≠ K) :
    Disjoint J (activeFoot G M C Uj K) := by
  apply disjoint_left.mpr
  intro x i b
  rcases mem_union.mp b with a|a
  · exact disjoint_left.mp (ordinaryApart (c j) (c k) n) i a
  obtain ⟨Q,q,r⟩ := mem_biUnion.mp a
  exact disjoint_left.mp ((clearProperties q).2.2 _ j n) i r

theorem lockAvoid (m : Match G M) (c : C ⊆ ordinary G X) (j : J ∈ C)
    (i : e ∈ locked G M C Uj) : ¬e ⊆ J := by
  rcases mem_union.mp i with a|a
  · exact (mem_filter.mp a).2 J j
  obtain ⟨K,k,b⟩ := mem_biUnion.mp a
  obtain ⟨⟨x,t,l⟩,n⟩ := footEdge m b
  by_cases r : J = K
  · exact r.symm ▸ n
  exact fun s => disjoint_left.mp (ordinaryApart (c j) (c k) r) (s t) l

theorem restTracks (m : Match G M) (j : J ∈ C) :
    Tracks (M \ locked G M C Uj) (activeFoot G M C Uj J) := by
  intro e i x t b
  obtain ⟨a,n⟩ := mem_sdiff.mp i
  exact trackOutside m a (fun p => n (mem_union_right _ (mem_biUnion.mpr ⟨_,j,p⟩))) t b

theorem normalContact (v : verts G ⊆ X) (m : Match G M) (c : C ⊆ ordinary G X)
    (j : J ∈ C) (u : Exterior G X J (Uj J)) (q : Q ∈ clearPockets G M J (Uj J) C)
    (i : e ∈ M) (a : x ∈ e) (b : x ∈ J) (l : y ∈ e) (r : y ∈ Q) :
    e ∈ M \ locked G M C Uj := by
  obtain ⟨t,d,se⟩ := clearProperties q
  have no := (mem_sdiff.mp (u.sub ((memBlocks.mp t).1.1 r))).2
  have n : x ≠ y := fun h => no (h ▸ b)
  have eq := twoEndpoints (m.two _ i) a l n
  refine mem_sdiff.mpr ⟨i,?_⟩
  intro f
  rcases mem_union.mp f with p|p
  · have w := (mem_inter.mp (mem_filter.mp p).1).2
    exact no ((ordinaryClosed v (c j)).2 _ b _ (v (memV.mpr ⟨_,m.sub i,l⟩)) ⟨n,eq.symm ▸ w⟩)
  obtain ⟨K,k,s⟩ := mem_biUnion.mp p
  by_cases z : K = J
  · subst K
    apply crossesOutside (m.two _ i) (mem_filter.mp s).2
    exact (normalTrack m t d i l r).trans (union_subset_union (Subset.refl _)
      (fun _ h => mem_biUnion.mpr ⟨_,q,h⟩))
  obtain ⟨w,o,p⟩ := (footEdge m s).1
  rw [← eq] at o
  rcases mem_insert.mp o with h|h
  · exact disjoint_left.mp (ordinaryApart (c j) (c k) (Ne.symm z)) b (h ▸ p)
  exact disjoint_left.mp (se _ k z) (mem_singleton.mp h ▸ p) r

theorem fullActive (v : verts G ⊆ X) (w : Witness G M h) (j : J ∈ active G M X h)
    (u : Exterior G X J Y) :
    (loss M (J ∪ Y)).card = 2 ∧ FullSelection G J Y (loss M (J ∪ Y))
      (inside M (J ∪ Y)) (componentCap G M J) := by
  have s := (ordinaryBalance v w j u).2.2
  have eq : inside (inside M (J ∪ Y)) J = inside M J := by
    ext e
    simp only [inside,mem_filter]
    exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,a.2.trans subset_union_left⟩,a.2⟩⟩
  refine ⟨?_,lossPM w.1 _,?_⟩
  · unfold loss
    rw [card_sdiff_of_subset (insideVerts _ _),(insidePart w.1 _).count]
    omega
  rw [eq]
  refine ⟨capScore v (mem_filter.mp j).1 u M,?_⟩
  have a : componentCap G M J ≤ h := by
    refine bestLe ?_
    intro F f t
    exact (card_le_card (inter_subset_inter (Subset.refl _) (filter_subset _ _))).trans
      ((bestGe f t _).trans w.2.2)
  refine (a.trans_lt (mem_filter.mp j).2).trans_le (card_le_card ?_)
  intro e i
  exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp i).1).1,(mem_filter.mp i).2⟩

theorem footSize (v : verts G ⊆ X) (w : Witness G M h) (j : J ∈ active G M X h)
    (u : Exterior G X J Y) :
    (boundary M (foot J (clearPockets G M J Y (active G M X h)))).card ≤
      2 + (5*h+1)*(3*h+2) := by
  let C := active G M X h
  let Z := loss M (J ∪ Y)
  let T := specialPockets G J Y Z C ∅
  have cc : C ⊆ ordinary G X := filter_subset _ _
  obtain ⟨two,p⟩ := fullActive v w j u
  obtain ⟨E,W,Bq,s,r,ok,_⟩ := projectFull v (cc j) u sdiff_subset two p
  have bound := specialBound v j cc u (activeCount v w.2.2 _) two.le
    (w.1.part (empty_subset _)) (by simp)
  have b : componentCap G M J ≤ h := by
    refine bestLe ?_
    intro F f t
    exact (card_le_card (inter_subset_inter (Subset.refl _) (filter_subset _ _))).trans
      ((bestGe f t _).trans w.2.2)
  let S := Z ∪ T.biUnion (portSet G J)
  refine (matchHits (S := S) w.1 (filter_subset _ _) ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add two.le (card_biUnion_le.trans ?_)))
  · intro e i
    obtain ⟨x,t,l⟩ := (footEdge w.1 i).1
    refine ⟨_,t,?_⟩
    by_cases xz : x ∈ Z
    · exact mem_union_left _ xz
    have a : x ∈ verts (inside M (J ∪ Y)) := by
      by_contra n
      exact xz (mem_sdiff.mpr ⟨mem_union_left _ l,n⟩)
    obtain ⟨f,k,o⟩ := memV.mp a
    have mi := (mem_filter.mp i).1
    have eq := w.1.uniq mi (mem_filter.mp k).1 t o
    subst f
    obtain ⟨y,h,d⟩ := not_subset.mp (crossesOutside (w.1.two _ mi) (mem_filter.mp i).2)
    have n : y ∉ J := fun r => d (mem_union_left _ r)
    obtain ⟨Q,q,g⟩ := blockExists G ((mem_union.mp ((mem_filter.mp k).2 h)).resolve_left n)
    have st : Q ∈ T := by
      by_contra no
      exact d (mem_union_right _ (mem_biUnion.mpr ⟨Q,mem_sdiff.mpr ⟨q,no⟩,g⟩))
    have ne : x ≠ y := fun a => n (a ▸ l)
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,st,mem_filter.mpr ⟨l,_,g,ne,
      (twoEndpoints (w.1.two _ mi) t h ne).symm ▸ w.1.sub mi⟩⟩)
  refine (sum_le_sum (g := fun _ => 3*h+2) ?_).trans ?_
  · intro Q i
    have q : Q ∈ blocks G Y := by
      rcases mem_union.mp i with l|l
      · rcases mem_union.mp l with z|z <;> exact (mem_filter.mp z).1
      exact (mem_filter.mp l).1
    exact (activePorts v (cc j) u q r s.two ok).trans (by omega)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  exact Nat.mul_le_mul_right _ bound

end C3
