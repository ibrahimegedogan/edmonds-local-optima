module
public import GoodRun

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {pot : V → ℚ} {zt : Finset V → ℚ} {i j m : ℕ}

def units (pot : V → ℚ) (x : V) := (1000 * pot x).floor

def RunCuts (L M : Edges V) (pot : V → ℚ) (zt : Finset V → ℚ)
    (D : ℕ → Finset V) (r : ℕ) :=
  ∀ i < 14, D i ∈ zeroCuts L M ∧ 99/100 ≤ zt (D i) ∧ slot (D i) = r+i ∧
    r+i ∉ (costly M L pot zt).image (affected L M)

theorem extractRun (b : Brick G X) (d : Dual G X L (pmVec M) pot zt)
    (v : tau X L pot zt ≤ 2) (l : Reduced X L x) (i : x ∈ X) (j : y ∈ X) (ne : x ≠ y)
    (p : PM G (X \ {x,y}) M) (sz : X.card = 2*m) (big : 4216 ≤ m) :
    ∃ D r, RunCuts L M pot zt D r := by
  let A := (heavyShore L M zt).image slot
  let B := (costly M L pot zt).image (affected L M)
  have sub : A ⊆ range (m-2) := by
    intro s a
    obtain ⟨S,t,rfl⟩ := mem_image.mp a
    exact (slotSize d l sz (mem_filter.mp t).1).2
  have bound := goodCount b d v l i j ne p sz (by omega)
  have b1 : (range (m-2) \ (A \ B)).card ≤ 300 := by
    have h : range (m-2) \ (A \ B) ⊆ (range (m-2) \ A) ∪ B := by
      intro u; simp; tauto
    refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
    rw [card_sdiff_of_subset sub,card_range]
    have z : B.card ≤ (costly M L pot zt).card := card_image_le
    have := card_le_card sub
    rw [card_range] at this
    unfold A at *
    omega
  obtain ⟨r,h⟩ := fourteen big b1
  have pick (i) (a : i < 14) := mem_image.mp (mem_sdiff.mp (h _ a)).1
  choose! D q t using pick
  exact ⟨D,r,fun i a => ⟨(mem_filter.mp (q _ a)).1,(mem_filter.mp (q _ a)).2,
    t _ a,(mem_sdiff.mp (h _ a)).2⟩⟩

theorem layerSelected (d : Dual G X L (pmVec M) pot zt) (l : Reduced X L x)
    (p : PM G (X \ {x,y}) M) (a : x ∈ X) (b : y ∈ X) (n : x ≠ y)
    (q : S ∈ zeroCuts L M) (r : T ∈ zeroCuts L M) (size : (T \ S).card = 2) :
    T \ S ∈ M := by
  have odd (S) (i : S ∈ L) := And.intro (d.1 _ i).1 (d.1 _ i).2.1
  have ys := zeroChain p a b n l odd _ q
  have xt := (l.2 _ (mem_filter.mp r).1).1
  obtain ⟨u,h⟩ := card_pos.mp (by omega : 0 < (T \ S).card)
  obtain ⟨ut,us⟩ := mem_sdiff.mp h
  have m : u ∈ verts M := p.2.symm.subset (mem_sdiff.mpr
    ⟨(odd _ (mem_filter.mp r).1).1 ut,by
      simp only [mem_insert,mem_singleton]; grind⟩)
  obtain ⟨e,i,j⟩ := memV.mp m
  have tr (U) (k : U ∈ zeroCuts L M) (x) (z : x ∈ e) (l : x ∈ U) : e ⊆ U :=
    trackOutside p.1 i (eq_empty_iff_forall_notMem.mp (mem_filter.mp k).2 _) z l
  have eq : e = T \ S := eq_of_subset_of_card_le
    (fun v a => mem_sdiff.mpr ⟨tr _ r u j ut a,fun g => us (tr _ q v a g j)⟩)
    (by rw [size,p.1.two _ i])
  exact eq ▸ i

theorem layerConstant (d : Dual G X L (pmVec M) pot zt) (l : Reduced X L x)
    (s : S ∈ L) (t : T ∈ L) (_sub : S ⊆ T) (eq : T \ S = {a,b})
    (q : U ∈ L) (i : a ∈ U) : b ∈ U := by
  by_contra n
  have h : a ∈ T \ S := eq.symm.subset (mem_insert_self _ _)
  have g : b ∈ T \ S := eq.symm.subset (by simp)
  have u : U ⊆ T := (comparableAt l d (mem_insert_of_mem q) (mem_insert_of_mem t) i
    (mem_sdiff.mp h).1).resolve_right (fun z => n (z (mem_sdiff.mp g).1))
  have one : U ⊆ insert a S := by
    intro z j
    by_cases k : z ∈ S
    · exact mem_insert_of_mem k
    have p := eq.subset (mem_sdiff.mpr ⟨u j,k⟩)
    simp at p
    rcases p with rfl|rfl
    · exact mem_insert_self _ _
    contradiction
  rcases l.1 U q S s with v|v|v
  · exact (mem_sdiff.mp h).2 (v i)
  · have z := Subset.antisymm one (insert_subset i v)
    have a := (d.1 _ s).2.1
    have b := (d.1 _ q).2.1
    rw [z,card_insert_of_notMem (mem_sdiff.mp h).2] at b
    omega
  have k := card_le_one.mpr (show ∀ r ∈ U, ∀ z ∈ U, r = z from by
    intro r j z k
    exact ((mem_insert.mp (one j)).resolve_right (disjoint_left.mp v j)).trans
      ((mem_insert.mp (one k)).resolve_right (disjoint_left.mp v k)).symm)
  have := (l.2 _ q).2.1
  omega

theorem flatLoad (d : Dual G X L (pmVec M) pot zt) (l : Reduced X L x)
    (s : S ∈ L) (t : T ∈ L) (sub : S ⊆ T) (eq : T \ S = {a,b}) (ne : a ≠ b) :
    loadCut L zt {a,b} = 0 := by
  apply sum_eq_zero
  intro U q
  have n : ¬crosses U {a,b} := by
    rw [pairCross ne]
    exact fun z => z.elim (fun h => h.2 (layerConstant d l s t sub eq q h.1))
      (fun h => h.2 (layerConstant d l s t sub (eq.trans (pair_comm _ _)) q h.1))
  simp [n]

end C3
