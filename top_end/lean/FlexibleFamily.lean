module
public import PathGaps

@[expose] public section
noncomputable section
open Classical Finset
namespace TopEnd
namespace Line
variable {G F M : Edges ℕ} {s t n x y i j k l : ℕ} {D E : ℕ → ℕ → Prop}

/-- Vertex 2i is the input of pair i, vertex 2i+1 its output.
    The last pair consists of x and y. All indices start at zero. -/
def wires (t x y : ℕ) :=
  y = x+1 ∨
  (x%2=0 ∧ x+6 ≤ 2*t ∧ y=x+4) ∨
  (x%2=1 ∧ 3 ≤ x ∧ x+5 ≤ 2*t ∧ y=x+3) ∨
  ((x+3=2*t ∨ x+4=2*t) ∧ y=2*t+1)

def fan (t : ℕ) := graph (2*(t+1)) (wires t)
def old (t x y : ℕ) := y=x+1 ∧ ((x%2=1 ∧ x+2 < 2*t) ∨ x=2*t)
def witness (t : ℕ) := graph (2*(t+1)) (old t)

def choice (t s : ℕ) := s%2=0 ∧ s+4 ≤ 2*t

def tile (t s x y : ℕ) :=
  (x < s ∧ even x y) ∨
  (x=s ∧ ((s+4 = 2*t ∧ y=2*t+1) ∨ (s+6 ≤ 2*t ∧ y=x+4))) ∨
  (x=s+1 ∧ y=x+1) ∨
  (s+3 ≤ x ∧ x%2=1 ∧ x+5 ≤ 2*t ∧ y=x+3) ∨
  (s+6 ≤ 2*t ∧ x+3=2*t ∧ y=2*t+1) ∨
  (x+1=2*t ∧ y=x+1)

theorem baseline (t : ℕ) :
    MaxM (fan t) (graph (2*(t+1)) even) ∧ nu (fan t) = t+1 :=
  diagonal fun _ _ _ _ h => .inl h.1

theorem witnessSize (pos : 3 ≤ t) :
    Match (fan t) (witness t) ∧ (witness t).card = t := by
  have m : Match (fan t) (witness t) :=
    graphMatch (fun _ _ _ _ h => .inl h.1) (by unfold old; intros; omega)
  have eq : witness t = insert ({2*t,2*t+1} : Finset ℕ) (graph (2*t) odd) := by
    ext e
    simp only [witness,mem_insert,graphMem]
    constructor
    · rintro ⟨x,y,l,r,⟨z,h|h⟩,rfl⟩
      · exact Or.inr ⟨x,y,l,by omega,⟨z,h.1⟩,rfl⟩
      subst y x
      exact Or.inl rfl
    rintro (rfl|⟨x,y,l,r,⟨z,h⟩,rfl⟩)
    · exact ⟨2*t,2*t+1,by omega,by omega,⟨rfl,Or.inr rfl⟩,rfl⟩
    exact ⟨x,y,l,by omega,⟨z,.inl ⟨h,by omega⟩⟩,rfl⟩
  have ne : ({2*t,2*t+1} : Finset ℕ) ∉ graph (2*t) odd := by
    intro e
    have := mem_range.mp (graphBound (2*t) odd (memV.mpr ⟨_,e,(by simp : 2*t ∈ ({2*t,2*t+1} : Finset ℕ))⟩))
    omega
  exact ⟨m,by rw [eq,card_insert_of_notMem ne,oddCard (by omega)]; omega⟩

set_option maxHeartbeats 3500000 in
theorem tiling (c : choice t s) : MaxM (fan t) (graph (2*(t+1)) (tile t s)) := by
  unfold choice at c
  have m : Match (fan t) (graph (2*(t+1)) (tile t s)) := by
    apply graphMatch
    · unfold wires tile even
      intros
      omega
    intro a b d e i j p k l q v
    unfold tile even at p q
    rcases p with p|p|p|p|p|p <;> rcases q with q|q|q|q|q|q <;> omega
  refine (graphMax m ?_).1
  intro x l
  by_cases z : x < s
  · refine ⟨x-x%2,x-x%2+1,by omega,by omega,Or.inl ⟨by omega,rfl,by omega⟩,by omega⟩
  by_cases i : x = s ∨ (s+6 ≤ 2*t ∧ x=s+4) ∨ (s+4 = 2*t ∧ x=2*t+1)
  · by_cases d : s+4 = 2*t
    · exact ⟨s,2*t+1,by omega,by omega,Or.inr (.inl ⟨rfl,.inl ⟨d,rfl⟩⟩),by omega⟩
    exact ⟨s,s+4,by omega,by omega,Or.inr (.inl ⟨rfl,.inr ⟨by omega,rfl⟩⟩),by omega⟩
  by_cases v : x=s+1 ∨ x=s+2
  · exact ⟨s+1,s+2,by omega,by omega,.inr (.inr (.inl ⟨rfl,rfl⟩)),v⟩
  by_cases a : x+1=2*t ∨ x=2*t
  · exact ⟨2*t-1,2*t,by omega,by omega,
      .inr (.inr (.inr (.inr (.inr ⟨by omega,by omega⟩)))),by omega⟩
  by_cases b : x+3=2*t ∨ x=2*t+1
  · exact ⟨2*t-3,2*t+1,by omega,by omega,
      .inr (.inr (.inr (.inr (.inl ⟨by omega,by omega,rfl⟩)))),by omega⟩
  by_cases u : x%2=1
  · exact ⟨x,x+3,by omega,by omega,
      .inr (.inr (.inr (.inl ⟨by omega,u,by omega,rfl⟩))),.inl rfl⟩
  exact ⟨x-3,x,by omega,l,
    .inr (.inr (.inr (.inl ⟨by omega,by omega,by omega,by omega⟩))),.inr rfl⟩

theorem allAllowed (pos : 3 ≤ t) (e : Finset ℕ) (h : e ∈ fan t) : Allowed (fan t) e := by
  obtain ⟨x,y,l,u,v,rfl⟩ := graphMem.mp h
  have use (s) (z : choice t s) (w : tile t s x y) :
      Allowed (fan t) {x,y} :=
    ⟨_,tiling z,graphMem.mpr ⟨x,y,l,u,w,rfl⟩⟩
  rcases v with r|r|r|r
  · by_cases a : x%2=0
    · exact ⟨_,(baseline t).1,graphMem.mpr ⟨x,y,l,u,⟨r,a⟩,rfl⟩⟩
    by_cases b : x+1=2*t
    · exact use 0 (by unfold choice; omega) (.inr (.inr (.inr (.inr (.inr ⟨b,r⟩)))))
    exact use (x-1) (by unfold choice; omega) (.inr (.inr (.inl ⟨by omega,r⟩)))
  · exact use x (by unfold choice; omega) (.inr (.inl ⟨rfl,.inr r.2⟩))
  · exact use 0 (by unfold choice; omega) (.inr (.inr (.inr (.inl ⟨r.2.1,r.1,r.2.2⟩))))
  rcases r.1 with a|a
  · exact use 0 (by unfold choice; omega) (.inr (.inr (.inr (.inr (.inl ⟨by omega,a,r.2⟩)))))
  exact use x (by unfold choice; omega) (.inr (.inl ⟨rfl,.inl ⟨a,r.2⟩⟩))

theorem noForced (pos : 3 ≤ t) : fixed (fan t) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e h
  have a := (mem_filter.mp h).2
  obtain ⟨x,y,l,r,v,rfl⟩ := graphMem.mp (a _ (baseline t).1)
  have q := (pairMem l r).mp (a _ (tiling (show choice t 0 by unfold choice; omega)))
  unfold tile at q
  unfold even at v
  omega

def adj5 (G : Edges ℕ) (x y : ℕ) := ({x,y} : Finset ℕ) ∈ G

theorem cycle (pos : 3 ≤ t) :
    adj5 (fan t) 0 1 ∧ adj5 (fan t) 1 2 ∧ adj5 (fan t) 2 3 ∧
    adj5 (fan t) 3 4 ∧ adj5 (fan t) 0 4 := by
  unfold adj5 fan
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    rw [pairMem (by omega) (by omega)]
    unfold wires
    omega

/-- The first absent diagonal must be replaced by one of the two long
    edges starting at its even endpoint. -/
theorem firstJump (m : MaxM (fan t) F) (p : s%2=0) (r : s < 2*(t+1))
    (before : ∀ z < s, z%2=0 → ({z,z+1} : Finset ℕ) ∈ F)
    (miss : ({s,s+1} : Finset ℕ) ∉ F) :
    choice t s ∧ ∃ b, ((s+4 = 2*t ∧ b=2*t+1) ∨ (s+6 ≤ 2*t ∧ b=s+4)) ∧
      ({s,b} : Finset ℕ) ∈ F := by
  obtain ⟨a,b,l,_,d,h,w⟩ := incident m.toMatch (by rw [m.size,(baseline t).2]) r
  have ge : s ≤ a := by
    by_contra! lt
    have e := before (a-a%2) (by omega) (by omega)
    have := clash m.toMatch e h (by omega) l (by omega)
    omega
  have eq : s=a := by omega
  subst a
  have ne : b ≠ s+1 := fun e => miss (e ▸ h)
  unfold wires at d
  exact ⟨⟨p,by omega⟩,b,by omega,h⟩

set_option maxHeartbeats 700000 in
/-- After a jump every odd vertex takes its first available partner.
    For each later odd vertex its two adjacent even vertices are already
    covered, except for the final edge into vertex 2t. -/
theorem afterJump (m : MaxM (fan t) F) (c : choice t s)
    (jump : (s+4 = 2*t ∧ j=2*t+1) ∨ (s+6 ≤ 2*t ∧ j=s+4))
    (hj : ({s,j} : Finset ℕ) ∈ F)
    (l : x < y) (r : y < 2*(t+1)) (d : tile t s x y) (gt : s < x) :
    ({x,y} : Finset ℕ) ∈ F := by
  unfold choice at c
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    have oddX : x%2=1 := by unfold tile at d; omega
    obtain ⟨a,b,ab,ub,w,h,v⟩ := incident m.toMatch (by rw [m.size,(baseline t).2])
      (x:=x) (by omega)
    have avoid (u z : ℕ) (lt : u < x) (uz : u < z) (ne : z ≠ x)
        (f : ({u,z} : Finset ℕ) ∈ F) : a ≠ u ∧ a ≠ z ∧ b ≠ u ∧ b ≠ z := by
      by_contra bad
      have := clash m.toMatch h f ab uz (by omega)
      omega
    have hs := avoid s j gt (by omega) (by omega) hj
    have busy (z : ℕ) (ez : z%2=0) (sz : s ≤ z) (tz : z < 2*t) (xz : z ≤ x+1)
        (first : z ≠ s+2 ∨ s+1 < x) : a ≠ z ∧ b ≠ z := by
      by_cases eq : z=s ∨ z=s+4
      · omega
      by_cases next : z=s+2
      · have f := ih (s+1) (by omega) (y:=z) (by omega) (by omega)
          (.inr (.inr (.inl ⟨rfl,by omega⟩))) (by omega)
        exact ⟨(avoid (s+1) z (by omega) (by omega) (by omega) f).2.1,
          (avoid (s+1) z (by omega) (by omega) (by omega) f).2.2.2⟩
      have f := ih (z-3) (by omega) (y:=z) (by omega) (by omega)
        (.inr (.inr (.inr (.inl ⟨by omega,by omega,by omega,by omega⟩)))) (by omega)
      have u := avoid (z-3) z (by omega) (by omega) (by omega) f
      exact ⟨u.2.1,u.2.2.2⟩
    unfold tile at d
    have prev := busy (x-1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have next : s+1 < x → x+1 < 2*t → a ≠ x+1 ∧ b ≠ x+1 :=
      fun q z => busy (x+1) (by omega) (by omega) z le_rfl (.inr q)
    unfold wires at w
    have eq : a=x ∧ b=y := by
      rcases d with d|d|d|d|d|d <;> omega
    rwa [← eq.1,← eq.2]

/-- All perfect matchings, indexed by the first missing diagonal or by
    the absence of a jump. -/
theorem fanEnumeration : MaxM (fan t) F ↔
    F = graph (2*(t+1)) even ∨ ∃ s, choice t s ∧ F = graph (2*(t+1)) (tile t s) := by
  constructor
  · intro m
    by_cases ex : ∃ s, s%2=0 ∧ s < 2*(t+1) ∧ ({s,s+1} : Finset ℕ) ∉ F
    · let s := Nat.find ex
      obtain ⟨p,r,miss⟩ := Nat.find_spec ex
      have before (z : ℕ) (l : z < s) (e : z%2=0) : ({z,z+1} : Finset ℕ) ∈ F := by
        by_contra bad
        exact Nat.find_min ex l ⟨e,by omega,bad⟩
      obtain ⟨c,j,jump,hj⟩ := firstJump m p r before miss
      refine .inr ⟨s,c,Eq.symm (eq_of_subset_of_card_le ?_ (by rw [m.size,(tiling c).size]))⟩
      intro e u
      obtain ⟨x,y,a,b,d,rfl⟩ := graphMem.mp u
      by_cases w : s < x
      · exact afterJump m c jump hj a b d w
      change s%2=0 at p
      change (s+4 = 2*t ∧ j=2*t+1) ∨ (s+6 ≤ 2*t ∧ j=s+4) at jump
      unfold tile even at d
      by_cases eq : x=s
      · rwa [eq,show y=j by omega]
      rw [show y=x+1 by omega]
      exact before _ (by omega) (by omega)
    left
    symm
    apply eq_of_subset_of_card_le _ (by rw [m.size,(baseline t).1.size])
    intro e u
    obtain ⟨x,y,a,b,⟨rfl,p⟩,rfl⟩ := graphMem.mp u
    exact byContradiction fun n => ex ⟨x,p,by omega,n⟩
  rintro (rfl|⟨s,c,rfl⟩)
  · exact (baseline t).1
  exact tiling c

theorem fanOverlap (m : MaxM (fan t) F) : (F ∩ witness t).card = 1 := by
  apply card_eq_one.mpr
  rcases fanEnumeration.mp m with rfl|⟨s,c,rfl⟩
  · refine ⟨{2*t,2*t+1},?_⟩
    ext e
    rw [mem_singleton,mem_inter]
    constructor
    · rintro ⟨u,v⟩
      obtain ⟨x,y,l,r,⟨rfl,p⟩,rfl⟩ := graphMem.mp u
      have := ((pairMem l r).mp v).2
      rw [show x=2*t by omega]
    rintro rfl
    exact ⟨graphMem.mpr ⟨2*t,2*t+1,by omega,by omega,⟨rfl,by omega⟩,rfl⟩,
      graphMem.mpr ⟨2*t,2*t+1,by omega,by omega,⟨rfl,.inr rfl⟩,rfl⟩⟩
  unfold choice at c
  refine ⟨{s+1,s+2},?_⟩
  ext e
  rw [mem_singleton,mem_inter]
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨x,y,l,r,d,rfl⟩ := graphMem.mp u
    have h := (pairMem l r).mp v
    unfold old at h
    unfold tile even at d
    rw [show x=s+1 by omega,show y=s+2 by omega]
  rintro rfl
  exact ⟨graphMem.mpr ⟨s+1,s+2,by omega,by omega,.inr (.inr (.inl ⟨rfl,rfl⟩)),rfl⟩,
    graphMem.mpr ⟨s+1,s+2,by omega,by omega,⟨rfl,.inl ⟨by omega,by omega⟩⟩,rfl⟩⟩

theorem witnessAllowed (pos : 3 ≤ t) (e : Finset ℕ) (h : e ∈ witness t) :
    Allowed (fan t) e :=
  allAllowed pos e ((witnessSize pos).1.sub h)

theorem fanCost (pos : 3 ≤ t) :
    ell (fan t) (witness t) = t ∧ t = nu (fan t) - 1 := by
  obtain ⟨m,k⟩ := witnessSize pos
  have n := (baseline t).2
  obtain ⟨F,f,e⟩ := lineMaximum (fan t) (witness t)
  have z := overlapSum m (by omega)
  have b : 1 = best (fan t) (nu (fan t)) (witness t) := (fanOverlap f).symm.trans e
  rw [show (witness t).card+1 = nu (fan t) by omega,← b] at z
  omega

theorem fanR (pos : 3 ≤ t) : R (fan t) = t ∧ t = nu (fan t) - 1 := by
  obtain ⟨m,k⟩ := witnessSize pos
  have n := (baseline t).2
  have low : t-1 < R (fan t) :=
    Riff.mpr ⟨_,m,by omega,by rw [(fanCost pos).1]; omega⟩
  have upper := Rle (fan t)
  have ne : R (fan t) ≠ nu (fan t) := by
    intro eq
    have h := (generalOne (by omega : 0 < nu (fan t))).mp eq
    obtain ⟨F,f⟩ := maximum (forb (fan t))
    have := f.size
    obtain ⟨e,u⟩ := card_pos.mp (show 0 < F.card by omega)
    obtain ⟨z,b⟩ := mem_filter.mp (f.sub u)
    exact b (allAllowed pos _ z)
  omega

theorem fanOverlapLe (m : MaxM (fan t) F) : (F ∩ witness t).card ≤ 1 :=
  (fanOverlap m).le

/-- The upper bound counts the diagonal and the possible jump sites.
    Each witness edge needs a distinct perfect matching for the reverse bound. -/
theorem fanCount (pos : 3 ≤ t) :
    ((matchings (fan t)).filter (MaxM (fan t))).card = t := by
  let P := (matchings (fan t)).filter (MaxM (fan t))
  let g := fun i => graph (2*(t+1)) (tile t (2*i))
  have sub : P ⊆ insert (graph (2*(t+1)) even) ((range (t-1)).image g) := by
    intro F u
    rcases fanEnumeration.mp (mem_filter.mp u).2 with rfl|⟨s,c,rfl⟩
    · exact mem_insert_self _ _
    unfold choice at c
    refine mem_insert_of_mem (mem_image.mpr ⟨s/2,mem_range.mpr (by omega),?_⟩)
    unfold g
    rw [show 2*(s/2)=s by omega]
  have upper := (card_le_card sub).trans (card_insert_le _ _)
  have count : ((range (t-1)).image g).card ≤ t-1 := card_image_le.trans_eq (card_range _)
  have cover : witness t ⊆ P.biUnion (fun F => F ∩ witness t) := by
    intro e h
    obtain ⟨F,f,u⟩ := witnessAllowed pos e h
    exact mem_biUnion.mpr ⟨F,mem_filter.mpr ⟨memM.mpr f.toMatch,f⟩,mem_inter.mpr ⟨u,h⟩⟩
  have lower := (card_le_card cover).trans card_biUnion_le
  rw [(witnessSize pos).2,sum_congr rfl
    (show ∀ F ∈ P, (F ∩ witness t).card = 1 from fun _ h => fanOverlap (mem_filter.mp h).2)]
    at lower
  simp at lower
  change P.card = t
  omega

end Line
end TopEnd

