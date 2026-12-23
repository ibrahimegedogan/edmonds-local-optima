module
public import MarkerLift

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {J Z Y : Finset V} {H L W : Edges V}
  {w zt : Finset V → ℚ} {pot : V → ℚ} {E : Finset V → Finset V}

theorem pmWeakDual (p : PM G X F) (d : Dual G X L w pot zt) :
    (∑ e ∈ F, w e) ≤ tau X L pot zt := by
  have a := slackIdentity p.1 L w zt pot
  rw [p.2] at a
  apply sub_nonneg.mp
  rw [a]
  apply add_nonneg (sum_nonneg fun _ i => (d.2 _ (p.1.sub i)).2)
  apply sum_nonneg
  intro S i
  obtain ⟨s,o,n⟩ := d.1 _ i
  have k := oddBoundary p s o
  exact mul_nonneg n (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ (boundary F S).card by omega)))

theorem optimalLaminar (g : Simple G) (v : verts G ⊆ X) (p : HasPM G X) (i : x ∈ X)
    (ok : ScoreOne G X M) :
    ∃ F L y z, PM G X F ∧ Reduced X L x ∧ Dual G X L (pmVec M) y z ∧
      tau X L y z = ∑ e ∈ F, pmVec M e ∧ tau X L y z ≤ 1 ∧
      (∀ A, PM G X A → (∑ e ∈ A, pmVec M e) ≤ tau X L y z) ∧
      ∀ K u r, Dual G X K (pmVec M) u r → tau X L y z ≤ tau X K u r := by
  have ne : (completions G X).Nonempty := by obtain ⟨_,m⟩ := p; exact ⟨_,memCompletions.mpr m⟩
  let w (A : Edges V) := ∑ e ∈ A, pmVec M e
  obtain ⟨F,j,k⟩ := bestAttain w ne
  have pm := memCompletions.mp j
  have bound (t) (h : Fractional G X (oddFamily X x) t) : valLP G (pmVec M) t ≤ w F := by
    obtain ⟨A,m,u⟩ := integralOfPM g v p i (pmVec M) t h
    rw [k]; exact u.trans (bestUpper w (memCompletions.mpr m))
  obtain ⟨L,y,z,l,d,a⟩ := reducedDual g v p i (fun _ _ => by unfold pmVec; split <;> simp) bound
  have eq := le_antisymm a (pmWeakDual pm d)
  refine ⟨F,L,y,z,pm,l,d,eq,?_,fun _ m => pmWeakDual m d,fun _ _ _ q => a.trans (pmWeakDual pm q)⟩
  obtain ⟨_,_,_,_,d',t⟩ := laminarScore g v p i ok
  exact a.trans ((pmWeakDual pm d').trans t)

theorem layoutLength {L : List (Finset V)} (h : Layout G H X Z L S W) : L.length ≤ S.card := by
  induction L generalizing S W with
  | nil => simp
  | cons T L ih =>
    rw [Layout] at h
    obtain ⟨t,_,_,u,_⟩ := h
    exact Nat.succ_le_of_lt ((ih u).trans_lt (card_lt_card t.1))

theorem tableLength {L : List (Finset V)} {r : Finset V → ℕ} {k : ℕ}
    (g : Simple G) (t : Table G H X Z r L S W k) : L.length ≤ S.card := by
  obtain ⟨_,l,_⟩ := (tableIff g H X Z r L S W k).mp t
  exact layoutLength l

def markedPorts (G : Edges V) (Y : Finset V) (E : Finset V → Finset V) :=
  (blocks G Y).biUnion fun Q => (E Q).image fun x => (Q,x)

theorem encodeSpecial (s : Special G J Y Z E) (sz : Z.card = 2) :
    markedPorts G Y E ⊆ (blocks G Y) ×ˢ J ∧ (markedPorts G Y E).card ≤ 2 ∧
    ∀ Q ∈ blocks G Y, E Q = J.filter fun x => (Q,x) ∈ markedPorts G Y E := by
  have sub (Q) (i : Q ∈ blocks G Y) : E Q ⊆ J :=
    fun _ j => s.sub (mem_union_right _ (mem_biUnion.mpr ⟨_,i,j⟩))
  refine ⟨?_,?_,?_⟩
  · intro p j
    obtain ⟨Q,i,h⟩ := mem_biUnion.mp j
    obtain ⟨x,k,rfl⟩ := mem_image.mp h
    exact mem_product.mpr ⟨i,sub _ i k⟩
  · unfold markedPorts
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun Q (_ : Q ∈ blocks G Y) =>
      card_image_le (s := E Q) (f := fun x => (Q,x)))).trans
    rw [sum_congr rfl s.holes,columnPartition,← sz]
    exact card_le_card inter_subset_left
  intro Q i
  ext x
  simp only [mem_filter,markedPorts,mem_biUnion,mem_image,Prod.mk.injEq]
  have := sub Q i
  grind

theorem markerSingleExcluded (p : Elementary G X) (f : BlockForm G X Z)
    (g : Simple G) (v : verts G ⊆ X) (m : PM G (X \ {x,y}) M) (i : x ∈ X) (j : y ∈ X)
    (n : x ≠ y) (ok : ScoreOne G X M) (l : Reduced X L x)
    (d : Dual G X L (pmVec M) pot zt) (t : tau X L pot zt ≤ 1)
    (k : S ∈ L) (pos : 0 < zt S) (link : e ∈ boundary M S)
    (cross : (e.image (markerAt G X)).card = 2) : (boundary M S).card ≠ 1 := by
  obtain ⟨u,b⟩ := mem_filter.mp link
  obtain ⟨F,q,a⟩ := markerAllowed g v p f (m.1.sub u) cross
  exact noSingleAllowed m i j n ok q u a (d.1 _ k).1 (d.1 _ k).2.1
    (l.2 _ k).2.1 (l.2 _ k).2.2 b (optimumSingle d t q u a k pos)


theorem perfectExteriorCounts (v : verts G ⊆ X) (p : HasPM G X) (s : J ⊆ X)
    (h : Exterior G X J Y) (m : Match G M) (holes : (X \ verts M).card = 2)
    (ok : ScoreOne G X A) (many : 2 ≤ (A ∩ inside M J).card) :
    (boundary M (J ∪ Y)).card ≤ 2 ∧
    ((X \ (J ∪ Y)) \ verts M).card = (boundary M (J ∪ Y)).card ∧
    2*(inside M (J ∪ Y)).card + 2 = (J ∪ Y).card := by
  let U := J ∪ Y
  have sub : U ⊆ X := union_subset s (h.sub.trans sdiff_subset)
  have mv := (vmono m.sub).trans v
  rw [card_sdiff_of_subset mv,m.count] at holes
  obtain ⟨N,n⟩ := maximum G
  have ev := pmEven (show HasPM G U from ⟨_,exteriorFull h n⟩)
  have size := (maxPM (by rw [allInside v]; exact n : MaxM (inside G X) N) p).2
  have maxSize := n.count
  rw [n.size,size] at maxSize
  have t := h.bound M m
  rw [card_sdiff_of_subset (show inside M (J ∪ Y) ⊆ M from filter_subset _ _)] at t
  have b := insidePart m U
  have le := card_le_card (insideVerts M U)
  rw [b.count] at le
  have ne : 2*(inside M U).card ≠ U.card := by
    intro eq
    obtain ⟨F,f,k⟩ := extendSaturated v sub (fun _ t => exteriorFull h t)
      (show PM G U (inside M U) from
        ⟨b,eq_of_subset_of_card_le (insideVerts _ _) (by rw [b.count,eq])⟩)
    have pm := maxPM (by rw [allInside v]; exact f : MaxM (inside G X) F) p
    have incl : inside M J ⊆ F := fun _ l => k (mem_filter.mpr
      ⟨(mem_filter.mp l).1,(mem_filter.mp l).2.trans subset_union_left⟩)
    obtain ⟨u,j⟩ := card_pos.mp (show 0 < (A ∩ inside M J).card by omega)
    obtain ⟨e,i,d⟩ := exists_mem_ne many u
    exact d (ok _ (mem_inter.mp i).1 _ (mem_inter.mp j).1
      ⟨_,pm,incl (mem_inter.mp i).2,incl (mem_inter.mp j).2⟩)
  have incidence := shoreCount m U
  have lim := card_le_card (inter_subset_right : verts M ∩ U ⊆ U)
  have eq : (X \ U) \ verts M = X \ (U ∪ verts M) := by ext; simp; tauto
  have count := card_union_add_card_inter U (verts M)
  rw [inter_comm,m.count] at count
  unfold U at *
  rw [eq,card_sdiff_of_subset (union_subset sub mv)]
  omega

end General
