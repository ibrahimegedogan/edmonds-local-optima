module
public import ShoreWeights

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z a b : V}

variable {t w : Finset V → ℚ}

theorem recombine (g : Simple G) (v : verts G ⊆ X) (s : S ⊆ X)
    (i : e ∈ boundary G S) (m : PM G (S \ e) M) (p : PM G ((X \ S) \ e) F)
    (w : Finset V → ℚ) :
    ∃ A, PM G X A ∧ (∑ d ∈ A, w d) = (∑ d ∈ M, w d) + (w e + ∑ d ∈ F, w d) := by
  have j := (mem_filter.mp i).1
  have k : e ⊆ X := fun _ l => v (memV.mpr ⟨_,j,l⟩)
  have d : Disjoint (verts M) (verts F) := by
    rw [m.2,p.2]; exact (sdiff_disjoint.symm.mono_left sdiff_subset).mono_right sdiff_subset
  have l : Disjoint M F := by
    apply disjoint_left.mpr
    intro f r h
    obtain ⟨y,o⟩ := card_pos.mp (by rw [m.1.two _ r]; decide : 0 < f.card)
    exact disjoint_left.mp d (memV.mpr ⟨_,r,o⟩) (memV.mpr ⟨_,h,o⟩)
  have q : PM G (X \ e) (M ∪ F) := ⟨m.1.merge p.1 d,by
    rw [joinVerts,m.2,p.2]; ext; simp; grind⟩
  have a : e ∉ M ∪ F := by
    obtain ⟨y,o⟩ := card_pos.mp (by rw [g _ j]; decide : 0 < e.card)
    intro r
    have b := memV.mpr ⟨_,r,o⟩
    rw [q.2] at b
    exact (mem_sdiff.mp b).2 o
  refine ⟨insert e (M ∪ F),?_,by rw [sum_insert a,sum_union l]; ring⟩
  obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp (g _ j)
  exact pmInsert ⟨n,j⟩ (k (by simp)) (k (by simp)) q

def preimagesAt (G : Edges V) (X S : Finset V) (a : V) (f : Finset V) :=
  (boundary G S).filter fun d => project S a d = f ∧ HasPM G ((X \ S) \ d)

def leftBonus (G : Edges V) (X S : Finset V) (a : V) (w : Finset V → ℚ) (f : Finset V) :=
  bestValue (preimagesAt G X S a f) fun d => w d + interiorValue G w (X \ S) d

theorem shoreComparison (g : Simple G) (v : verts G ⊆ X) (u : a ∉ S) (j : b ∉ X \ S)
    (p : Fraction G X t) (z : mass G t (X \ S) = 1)
    (h : IntegralPM (contract G (X \ S) b) (insert b (X \ S)) b) (w : Finset V → ℚ) :
    valLP G w t ≤
      (∑ d ∈ touching G S, t d * shoreWeight a w (leftBonus G X S a w) (project S a d)) +
      (∑ d ∈ touching G (X \ S), t d *
        shoreWeight b w (fun f => -interiorValue G w (X \ S) f) (project (X \ S) b d)) := by
  rw [touching,touching,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro d i
  have nn := p.1 _ i
  have dx : d ⊆ X := fun _ l => v (memV.mpr ⟨_,i,l⟩)
  obtain ⟨y,o⟩ := card_pos.mp (by rw [g _ i]; decide : 0 < d.card)
  by_cases r : Disjoint d S
  · have sub : d ⊆ X \ S := fun _ l => mem_sdiff.mpr ⟨dx l,disjoint_left.mp r l⟩
    have nd : ¬Disjoint d (X \ S) := not_disjoint_iff.mpr ⟨_,o,sub o⟩
    simp [r,nd,project,sub,shoreWeight,show b ∉ d from fun l => j (sub l)]
  rcases incidentCross g (show d ∈ touching G S from mem_filter.mpr ⟨i,r⟩) with sub|c
  · have dis : Disjoint d (X \ S) := sdiff_disjoint.symm.mono_left sub
    simp [r,dis,project,sub,shoreWeight,show a ∉ d from fun l => u (sub l)]
  have l : d ∈ boundary G S := mem_filter.mpr ⟨i,c⟩
  have k : d ∈ boundary G (X \ S) := by rw [complementBoundary g v]; exact l
  have nd := (mem_filter.mp (touchingCross k)).2
  have ia : a ∈ project S a d := by rw [crossingProject g l]; simp
  have ib : b ∈ project (X \ S) b d := by rw [crossingProject g k]; simp
  rw [ite_eq_left r,ite_eq_left nd,shoreWeight,shoreWeight,ite_eq_left ia,ite_eq_left ib,
    interiorValue,projectDelete g k j,← mul_add]
  rcases nn.eq_or_lt with n|n
  · simp [← n]
  have pm := supportedInterior g j p sdiff_subset z h k n
  have l' : d ∈ preimagesAt G X S a (project S a d) := mem_filter.mpr ⟨l,rfl,pm⟩
  apply mul_le_mul_of_nonneg_left _ nn
  rw [← sub_eq_add_neg,le_sub_iff_add_le]
  exact bestUpper (fun e => w e + interiorValue G w (X \ S) e) l'

theorem coupleShores (g : Simple G) (v : verts G ⊆ X) (s : S ⊆ X) (u : a ∉ S) (j : b ∉ X \ S)
    (p : Fraction G X t) (z : mass G t S = 1) (pos : ∀ e ∈ G, 0 < t e)
    (h : IntegralPM (contract G S a) (insert a S) a)
    (k : IntegralPM (contract G (X \ S) b) (insert b (X \ S)) b) (w : Finset V → ℚ) :
    ∃ F, PM G X F ∧ valLP G w t ≤ ∑ d ∈ F, w d := by
  have z' : mass G t (X \ S) = 1 := by rw [mass,complementBoundary g v]; exact z
  obtain ⟨e,i,M,m,c⟩ := shorePM g u p s z h w (leftBonus G X S a w)
  obtain ⟨f,r,A,n,d⟩ := shorePM g j p sdiff_subset z' k w (fun f => -interiorValue G w (X \ S) f)
  have l := (shoreComparison g v u j p z' k w).trans (add_le_add c d)
  have bnd : (∑ d ∈ A, w d) ≤ interiorValue G w (X \ S) (project (X \ S) b f) := by
    rw [interiorValue,projectDelete g r j]
    exact bestUpper _ (memCompletions.mpr n)
  have ei : e ∈ boundary G (X \ S) := by rw [complementBoundary g v]; exact i
  have ep := supportedInterior g j p sdiff_subset z' k ei (pos _ (mem_filter.mp i).1)
  have ne : (preimagesAt G X S a (project S a e)).Nonempty :=
    ⟨_,mem_filter.mpr ⟨i,rfl,ep⟩⟩
  obtain ⟨y,h1,h2⟩ := bestAttain (fun y => w y + interiorValue G w (X \ S) y) ne
  obtain ⟨iy,eq,B,pb⟩ := mem_filter.mp h1
  have ms : PM G (S \ y) M := by
    rw [← projectDelete g iy u,eq,projectDelete g i u]; exact m
  obtain ⟨F,if',af⟩ := bestAttain (fun R => ∑ d ∈ R, w d)
    (show (completions G ((X \ S) \ y)).Nonempty from ⟨B,memCompletions.mpr pb⟩)
  obtain ⟨R,rp,rw'⟩ := recombine g v s iy ms (memCompletions.mp if') w
  change (∑ d ∈ F, w d) = interiorValue G w (X \ S) y at af
  change w y + interiorValue G w (X \ S) y = leftBonus G X S a w (project S a e) at h2
  refine ⟨_,rp,?_⟩
  rw [rw',af,h2]
  linarith only [l,bnd]

theorem trimFraction (p : Fraction G X t) (w : Finset V → ℚ) :
    Fraction (supportG G t) X t ∧ (∀ S, mass (supportG G t) t S = mass G t S) ∧
    valLP (supportG G t) w t = valLP G w t := by
  have sub : supportG G t ⊆ G := filter_subset _ _
  have zero (e) (i : e ∈ G) (n : e ∉ supportG G t) : t e = 0 :=
    le_antisymm (le_of_not_gt fun a => n (mem_filter.mpr ⟨i,a⟩)) (p.1 e i)
  have eq (S) : mass (supportG G t) t S = mass G t S := by
    rw [massSum,massSum]
    exact sum_subset sub (fun e i n => by rw [zero e i n,zero_mul])
  refine ⟨⟨fun e i => p.1 _ (sub i),?_,fun S s o => (eq S).symm ▸ p.2.2 _ s o⟩,eq,?_⟩
  · intro x i
    rw [← p.2.1 x i]
    exact sum_subset sub (fun e i n => by simp [zero e i n])
  exact sum_subset sub (fun e i n => by rw [zero e i n,zero_mul])

theorem edmondsIntegral (g : Simple G) (v : verts G ⊆ X) (ev : X.card % 2 = 0)
    (i : x ∈ X) : IntegralPM G X x := by
  induction hx : X.card using Nat.strong_induction_on generalizing X G x with
  | ind n ih =>
    intro w t f
    obtain ⟨q,u,hq,nn,eq,obj,lb⟩ := optFraction g v (fullFraction g v ev f) w x
    have p := pmFeasible.mp hq
    by_cases strict : ∀ S ∈ oddFamily X x, 3 ≤ S.card → 3 ≤ (X \ S).card → mass G q S ≠ 1
    · obtain ⟨M,m,b⟩ := strictFacePM g v ev p u nn eq obj strict
      exact ⟨_,m,lb.trans_eq b⟩
    push Not at strict
    obtain ⟨S,j,c,d,z⟩ := strict
    obtain ⟨s,a,o⟩ := oddMem.mp j
    obtain ⟨b,y⟩ := card_pos.mp (by omega : 0 < S.card)
    have bt : b ∉ X \ S := by simp [y]
    have le := card_le_card s
    have sz := card_sdiff_of_subset s
    obtain ⟨p',m,r⟩ := trimFraction (fullFraction g v ev p) w
    let H := supportG G q
    have sub : H ⊆ G := filter_subset _ _
    have hg : Simple H := fun e l => g _ (sub l)
    have l1 := card_insert_of_notMem a
    have l2 := card_insert_of_notMem bt
    have left := ih _ (show (insert x S).card < n by omega) (contractSimple hg a)
      (contractAll H S x) (by omega) (mem_insert_self _ _) rfl
    have right := ih _ (show (insert b (X \ S)).card < n by omega) (contractSimple hg bt)
      (contractAll H (X \ S) b) (by omega) (mem_insert_self _ _) rfl
    obtain ⟨M,pm,k⟩ := coupleShores hg ((vmono sub).trans v) s a bt p' ((m S).trans z)
      (fun _ h => (mem_filter.mp h).2) left right w
    exact ⟨M,⟨pm.1.mono sub,pm.2⟩,(lb.trans_eq r.symm).trans k⟩

theorem integralOfPM (g : Simple G) (v : verts G ⊆ X) (p : HasPM G X)
    (i : x ∈ X) : IntegralPM G X x := by
  obtain ⟨F,h⟩ := p
  exact edmondsIntegral g v (by rw [← h.2,h.1.count]; omega) i

theorem laminarScore (g : Simple G) (v : verts G ⊆ X) (p : HasPM G X)
    (i : x ∈ X) (ok : ScoreOne G X M) :
    ∃ L y z, Reduced X L x ∧ Dual G X L (pmVec M) y z ∧ tau X L y z ≤ 1 :=
  dualScore g v p i (integralOfPM g v p i) ok

theorem bicriticalEight (g : Simple G) (v : verts G ⊆ X) (p : HasPM G X)
    (bc : Bicritical G X) (i : x ∈ X) (j : y ∈ X) (r : x ≠ y)
    (m : PM G (X \ {x,y}) M) (ok : ScoreOne G X M) (ns : ∀ S, ¬Split G M X S) :
    X.card ≤ 8 :=
  bicriticalViaIntegrality g v p bc i j r (integralOfPM g v p i) m ok ns

end General
