module
public import TwinKernel
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Classical Finset TopEnd
namespace General
variable {V : Type} {G M F A B : Edges V} {X K U S T e f : Finset V} {x y z : V} {h k n : ℕ}

def good (G M : Edges V) := Match G M ∧ M.card + 1 = nu G ∧ best G (nu G) M ≤ 1

theorem zeroRadius (G : Edges V) : beta G 0 = 0 := by
  have l : Local G 0 ∅ := ⟨blank _,fun _ a => (Nat.zero_le _).trans_lt a.gain⟩
  exact Nat.eq_zero_of_le_zero (by simpa using betaLe l)

theorem radiusScore (n3 : 3 ≤ nu G) : nu G - 1 ≤ R G ↔ ∃ M, good G M := by
  rw [show nu G - 1 ≤ R G ↔ nu G - 2 < R G by omega, Riff]
  constructor
  · rintro ⟨M,m,s,t⟩
    exact ⟨M,m,s,(test m s (by decide : 0 < 2) (by omega)).mp t⟩
  rintro ⟨M,m,s,t⟩
  exact ⟨M,m,s,(test m s (by decide : 0 < 2) (by omega)).mpr t⟩

theorem betaTwo (hn : 2 ≤ nu G) :
    beta G (nu G - 2) = if nu G = 2 then 0 else if nu G - 1 ≤ R G then nu G - 1 else nu G := by
  by_cases eq : nu G = 2
  · simp [eq,zeroRadius]
  rw [ite_eq_right eq]
  obtain ⟨M,m,s⟩ := attain G (nu G - 2)
  have f := forcedSize (c := 2) m (by omega)
  have u := m.1.le
  have d := strictDrop G (nu G - 2)
  split <;> omega

theorem betaTwoDecision (hn : 2 ≤ nu G) (b : ℕ) :
    beta G (nu G - 2) ≤ b ↔ nu G = 2 ∨ nu G ≤ b ∨ (nu G - 1 ≤ b ∧ ∃ M, good G M) := by
  rw [betaTwo hn]
  by_cases q : nu G = 2
  · simp [q]
  rw [ite_eq_right q, ← radiusScore (by omega)]
  split <;> omega

theorem pairScore (G W : Edges V) :
    best G (nu G) W ≤ 1 ↔
    ∀ F, MaxM G F → ∀ e ∈ W, ∀ f ∈ W, e ∈ F → f ∈ F → e = f := by
  constructor
  · intro b F m e p f q t u
    exact card_le_one.mp ((bestGe m.toMatch m.size W).trans b) e (mem_inter.mpr ⟨t,p⟩) f
      (mem_inter.mpr ⟨u,q⟩)
  intro a
  apply bestLe
  intro F m s
  apply card_le_one.mpr
  intro e p f q
  exact a F ⟨m,s⟩ e (mem_inter.mp p).2 f (mem_inter.mp q).2 (mem_inter.mp p).1 (mem_inter.mp q).1

def nb (G : Edges V) (x : V) := (verts G).filter (adj G x)
def fiber (G : Edges V) (X N : Finset V) := X.filter fun x => nb G x = N

theorem adjSym (h : adj G x y) : adj G y x := by
  exact ⟨h.1.symm,by rw [Finset.pair_comm]; exact h.2⟩

theorem memNb : y ∈ nb G x ↔ adj G x y :=
  ⟨fun v => (mem_filter.mp v).2, fun v =>
    mem_filter.mpr ⟨memV.mpr ⟨_,v.2,by simp⟩,v⟩⟩

theorem memFiber : x ∈ fiber G X U ↔ x ∈ X ∧ nb G x = U := mem_filter

theorem neighborClass (a : adj G x y) (X : Finset V) :
    fiber G X (nb G x) ⊆ nb G y := by
  intro b h
  apply memNb.mpr
  apply adjSym
  rw [← memNb,(memFiber.mp h).2]
  exact memNb.mpr a

theorem pairEq (s : Simple G) (l : e ∈ G) (u : x ∈ e) (v : y ∈ e) (n : x ≠ y) :
    adj G x y := by
  have q : ({x,y} : Finset V) = e :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,u,v]) (by rw [s _ l,card_pair n])
  exact ⟨n,q.symm ▸ l⟩

theorem independentIff (s : Simple G) :
    Independent G X ↔ ∀ x ∈ X, ∀ y ∈ X, ¬adj G x y := by
  constructor
  · intro i x a y b l
    exact l.1 (card_le_one.mp (i _ l.2) x (mem_inter.mpr ⟨by simp,a⟩) y
      (mem_inter.mpr ⟨by simp,b⟩))
  intro r e l
  apply card_le_one.mpr
  intro x a y b
  exact by_contra fun h => r x (mem_inter.mp a).2 y (mem_inter.mp b).2
    (pairEq s l (mem_inter.mp a).1 (mem_inter.mp b).1 h)

theorem fiberIndep (s : Simple G) (X U : Finset V) : Independent G (fiber G X U) := by
  apply (independentIff s).mpr
  intro x a y b d
  have t := memNb.mpr d
  rw [(memFiber.mp a).2,← (memFiber.mp b).2] at t
  exact (memNb.mp t).1 rfl

theorem fiberUse (s : Simple G) (m : Match G M) (X N : Finset V) :
    (verts M ∩ fiber G X N).card ≤ N.card := by
  let P := fiber G X N
  let J := M.filter fun e => ∃ x ∈ e, x ∈ P
  have j : Match G J := m.part (filter_subset _ _)
  have sub : verts M ∩ P ⊆ verts J ∩ P := by
    intro x p
    obtain ⟨l,r⟩ := mem_inter.mp p
    obtain ⟨e,i,t⟩ := memV.mp l
    exact mem_inter.mpr ⟨memV.mpr ⟨e,mem_filter.mpr ⟨i,x,t,r⟩,t⟩,r⟩
  have t : verts J ⊆ (verts J ∩ P) ∪ N := by
    intro y l
    by_cases b : y ∈ P
    · exact mem_union_left _ (mem_inter.mpr ⟨l,b⟩)
    obtain ⟨e,i,a⟩ := memV.mp l
    obtain ⟨_,x,q,c⟩ := mem_filter.mp i
    have d := memNb.mpr (pairEq s (j.sub i) q a (fun z => b (z ▸ c)))
    rw [(memFiber.mp c).2] at d
    exact mem_union_right _ d
  have h := (card_le_card t).trans (card_union_le _ _)
  rw [j.count] at h
  have b : (verts J ∩ P).card ≤ J.card := useBound j (fiberIndep s _ _)
  exact (card_le_card sub).trans (by omega)

def quota (h : ℕ) (N : Finset V) (q : ℕ) :=
  if N.card ≤ 2*h+2 then min q (N.card+2) else q

def Capped (G : Edges V) (X K : Finset V) (h : ℕ) :=
  K ⊆ X ∧ ∀ N, (fiber G K N).card = quota h N (fiber G X N).card

theorem capExists (G : Edges V) (X : Finset V) (h : ℕ) : ∃ K, Capped G X K h := by
  have ex (N : Finset V) : ∃ L ⊆ fiber G X N, L.card = quota h N (fiber G X N).card := by
    apply exists_subset_card_eq
    unfold quota
    split <;> omega
  choose pick sub size using ex
  let K := X.filter fun x => x ∈ pick (nb G x)
  refine ⟨K,filter_subset _ _,fun N => ?_⟩
  rw [← size]
  apply congrArg Finset.card
  ext x
  rw [memFiber]
  constructor
  · rintro ⟨a,b⟩
    have := (mem_filter.mp a).2
    rwa [b] at this
  intro l
  obtain ⟨a,b⟩ := memFiber.mp (sub N l)
  exact ⟨mem_filter.mpr ⟨a,by rwa [b]⟩,b⟩

theorem removedQuota (c : Capped G X K h) (l : x ∈ X \ K) :
    (nb G x).card ≤ 2*h+2 ∧ (fiber G K (nb G x)).card = (nb G x).card+2 ∧
    (nb G x).card+2 < (fiber G X (nb G x)).card := by
  have sub : fiber G K (nb G x) ⊆ fiber G X (nb G x) :=
    filter_subset_filter _ c.1
  have b := card_lt_card ((ssubset_iff_of_subset sub).mpr
    ⟨x,memFiber.mpr ⟨(mem_sdiff.mp l).1,rfl⟩,fun m => (mem_sdiff.mp l).2 (memFiber.mp m).1⟩)
  have e := c.2 (nb G x)
  unfold quota at e
  split at e <;> omega

theorem removedIndependent (s : Simple G) (c : Capped G X K h) : Independent G (X \ K) := by
  apply (independentIff s).mpr
  intro x a y b l
  have := (removedQuota c a).2.2
  have := (removedQuota c b).2.2
  have := card_le_card (neighborClass l X)
  have := card_le_card (neighborClass (adjSym l) X)
  omega

theorem repOf (c : Capped G X K h) (l : x ∈ X) :
    ∃ y ∈ K, nb G y = nb G x := by
  by_cases p : x ∈ K
  · exact ⟨x,p,rfl⟩
  have e := (removedQuota c (mem_sdiff.mpr ⟨l,p⟩)).2.1
  obtain ⟨y,t⟩ := card_pos.mp (show 0 < (fiber G K (nb G x)).card by omega)
  exact ⟨y,memFiber.mp t⟩

theorem capAdj (p : x ∈ K) (q : y ∈ K) :
    adj (trim G X K) x y ↔ adj G x y := by
  refine ⟨fun a => ⟨a.1,(mem_filter.mp a.2).1⟩,fun a => ⟨a.1,mem_filter.mpr ⟨a.2,?_⟩⟩⟩
  apply disjoint_left.mpr
  intro z u v
  simp only [mem_insert,mem_singleton] at u
  exact (mem_sdiff.mp v).2 (by rcases u with rfl|rfl <;> assumption)

theorem reducedNb (all : verts G ⊆ X) (p : x ∈ K) :
    nb (trim G X K) x = nb G x ∩ K := by
  ext z
  rw [mem_inter,memNb,memNb]
  constructor
  · intro a
    obtain ⟨v,d⟩ := mem_filter.mp a.2
    exact ⟨⟨a.1,v⟩,by_contra fun l => disjoint_left.mp d (by simp : z ∈ ({x,z} : Finset V))
      (mem_sdiff.mpr ⟨all (memV.mpr ⟨_,v,by simp⟩),l⟩)⟩
  exact fun t => (capAdj p t.2).mpr t.1

theorem unchangedClasses (c : Capped G X K h) (all : verts G ⊆ X)
    (p : x ∈ K) (q : y ∈ K) :
    nb (trim G X K) x = nb (trim G X K) y ↔ nb G x = nb G y := by
  rw [reducedNb all p,reducedNb all q]
  refine ⟨fun eq => ?_,fun eq => by rw [eq]⟩
  ext z
  by_cases a : z ∈ X
  · obtain ⟨t,u,v⟩ := repOf c a
    have r (b : V) : z ∈ nb G b ↔ t ∈ nb G b := by
      have sym (i j : V) : i ∈ nb G j ↔ j ∈ nb G i :=
        ⟨fun l => memNb.mpr (adjSym (memNb.mp l)),fun l => memNb.mpr (adjSym (memNb.mp l))⟩
      rw [sym z b,sym t b,v]
    rw [r x,r y]
    simpa [u] using (show t ∈ nb G x ∩ K ↔ t ∈ nb G y ∩ K by rw [eq])
  have l (b : V) : z ∉ nb G b := fun l => a (all (mem_filter.mp l).1)
  simp [l]

theorem survivingCap (c : Capped G X K h) (all : verts G ⊆ X) (N : Finset V)
    (small : N.card ≤ 2*h+2) :
    (fiber (trim G X K) K N).card ≤ N.card+2 := by
  by_cases nz : (fiber (trim G X K) K N).Nonempty
  · obtain ⟨x,l⟩ := nz
    obtain ⟨p,rfl⟩ := memFiber.mp l
    have eq : fiber (trim G X K) K (nb (trim G X K) x) = fiber G K (nb G x) := by
      ext y
      rw [memFiber,memFiber]
      exact and_congr_right fun u => unchangedClasses c all u p
    rw [eq,reducedNb all p]
    rw [reducedNb all p] at small
    by_cases sub : nb G x ⊆ K
    · rw [inter_eq_left.mpr sub] at small ⊢
      rw [c.2,quota,ite_eq_left small]
      exact min_le_right _ _
    obtain ⟨z,v,w⟩ := not_subset.mp sub
    have q := (removedQuota c (mem_sdiff.mpr ⟨all (mem_filter.mp v).1,w⟩)).2.1
    have u : fiber G K (nb G z) ⊆ nb G x ∩ K :=
      subset_inter (neighborClass (adjSym (memNb.mp v)) K) (filter_subset _ _)
    have := card_le_card u
    have := card_le_card (neighborClass (memNb.mp v) K)
    omega
  simp [not_nonempty_iff_eq_empty.mp nz]

def Fits (G : Edges V) (T : Finset V) :=
  ∀ N, (fiber G T N).card ≤ N.card+2

theorem fitExtra (s : Simple G) (m : Match G M) (d : (U \ verts M).card ≤ 2) :
    Fits G (verts M ∪ U) := by
  intro N
  have b : fiber G (verts M ∪ U) N ⊆
      (verts M ∩ fiber G (verts M) N) ∪ (U \ verts M) := by
    intro x q
    simp only [memFiber,mem_union,mem_inter,mem_sdiff] at q ⊢
    tauto
  exact (card_le_card b).trans ((card_union_le _ _).trans
    (Nat.add_le_add (fiberUse s m _ _) d))

theorem packLocal {T : Finset V} (s : Simple G) (c : Capped G X K h) (b : Fits G T) :
    ∃ p, relabel p G = G ∧ Disjoint (T.image p) (X \ K) ∧
      ∀ x ∈ T, x ∉ X \ K → p x = x := by
  by_cases z : Disjoint T (X \ K)
  · exact ⟨Equiv.refl _,by simp [relabel,show (image (id : V → V)) = id from by ext; simp],
      by simpa using z,fun _ _ _ => rfl⟩
  obtain ⟨a,l,hx⟩ := not_disjoint_iff.mp z
  have u := (removedQuota c hx).2.1
  have notSub : ¬ fiber G K (nb G a) ⊆ T := by
    intro bad
    have ss : fiber G K (nb G a) ⊆ fiber G T (nb G a) :=
      fun _ t => memFiber.mpr ⟨bad t,(memFiber.mp t).2⟩
    have := card_lt_card ((ssubset_iff_of_subset ss).mpr
      ⟨a,memFiber.mpr ⟨l,rfl⟩,fun t => (mem_sdiff.mp hx).2 (memFiber.mp t).1⟩)
    have := b (nb G a)
    omega
  obtain ⟨y,i,j⟩ := not_subset.mp notSub
  obtain ⟨yk,yn⟩ := memFiber.mp i
  let q := Equiv.swap a y
  have auto : relabel q G = G := twins s (fun t => by rw [← memNb,← memNb,yn])
  have desc (x) (t : x ∈ T) (bad : q x ∈ X \ K) : q x = x ∧ x ≠ a := by
    have n : x ≠ a := by
      rintro rfl
      exact (mem_sdiff.mp bad).2 ((show q x = y from Equiv.swap_apply_left _ _).symm ▸ yk)
    exact ⟨Equiv.swap_apply_of_ne_of_ne n (fun e => j (e ▸ t)),n⟩
  have small : ((T.image q) ∩ (X \ K)).card < (T ∩ (X \ K)).card := by
    apply card_lt_card
    have r : (T.image q) ∩ (X \ K) ⊆ (T ∩ (X \ K)).erase a := by
      intro x t
      obtain ⟨m,n⟩ := mem_inter.mp t
      obtain ⟨w,hw,rfl⟩ := mem_image.mp m
      obtain ⟨e,f⟩ := desc w hw n
      rw [e] at n ⊢
      exact mem_erase.mpr ⟨f,mem_inter.mpr ⟨hw,n⟩⟩
    exact lt_of_le_of_lt r (erase_ssubset (mem_inter.mpr ⟨l,hx⟩))
  have size : Fits G (T.image q) := by
    intro N
    have g : fiber G (T.image q) N ⊆ (fiber G T N).image q := by
      intro x t
      obtain ⟨m,n⟩ := memFiber.mp t
      obtain ⟨w,hw,rfl⟩ := mem_image.mp m
      refine mem_image_of_mem _ (memFiber.mpr ⟨hw,?_⟩)
      by_cases ha : w = a
      · subst w
        rw [show q a = y from Equiv.swap_apply_left _ _,yn] at n
        exact n
      rwa [show q w = w from Equiv.swap_apply_of_ne_of_ne ha (fun e => j (e ▸ hw))] at n
    exact (card_le_card g).trans (card_image_le.trans (b N))
  obtain ⟨p,v,d,stay⟩ := packLocal s c size
  refine ⟨q.trans p,?_,?_,?_⟩
  · have eq : relabel (q.trans p) G = relabel p (relabel q G) := by
      simp [relabel,image_image,Function.comp_def]
    rw [eq,auto,v]
  · simpa [image_image,Function.comp_def] using d
  intro x t ok
  have fix : q x = x := Equiv.swap_apply_of_ne_of_ne (fun e => ok (e.symm ▸ hx))
    (fun e => j (e ▸ t))
  exact (stay _ (mem_image_of_mem q t) (by rwa [fix])).trans fix
termination_by (T ∩ (X \ K)).card

theorem capNu (s : Simple G) (c : Capped G X K h) : nu (trim G X K) = nu G := by
  obtain ⟨M,m⟩ := maximum G
  obtain ⟨F,f⟩ := maximum (trim G X K)
  have b : Fits G (verts M) := by simpa using fitExtra s m.toMatch (U := ∅) (by simp)
  obtain ⟨p,a,t,_⟩ := packLocal s c b
  have z := (trimmed (m.toMatch.move a) (by rw [relV]; exact t)).le
  rw [relCard,m.size] at z
  exact le_antisymm (f.size.symm.trans_le (f.toMatch.mono (filter_subset _ _)).le) z

theorem capCost (hs : Simple G) (c : Capped G X K h)
    (m : Match (trim G X K) M) : ell (trim G X K) M = ell G M := by
  have v : Match G M := m.mono (filter_subset _ _)
  by_cases l : M.card < nu G
  · obtain ⟨A,a,s⟩ := shortest v l
    obtain ⟨p,u,d,fix⟩ := packLocal hs c (fitExtra hs v (a.ends v).le)
    have am := trimmed (a.valid.move u) (by
      rw [relV]; exact d.mono_left (image_mono _ subset_union_right))
    have hm : hit M (relabel p A) ⊆ hit M A := by
      intro e z
      obtain ⟨j,x,i,t⟩ := mem_filter.mp z
      have g := memV.mpr (show ∃ e ∈ M, x ∈ e from ⟨_,j,i⟩)
      have eq := fix _ (mem_union_left _ g) (disjoint_left.mp (stays m) g)
      rw [relV] at t
      obtain ⟨y,r,b⟩ := mem_image.mp t
      exact mem_filter.mpr ⟨j,x,i,p.injective (b.trans eq.symm) ▸ r⟩
    obtain ⟨B,y,t⟩ := extract am (M := M) ((card_le_card hm).trans_lt
      (a.gain.trans_eq (relCard _ _).symm))
    obtain ⟨C,c,e⟩ := shortest m (by rw [capNu hs c]; exact l)
    have c' : Aug G M C := ⟨c.valid.mono (filter_subset _ _),c.gain,c.minimal⟩
    exact le_antisymm (t.bound.trans ((card_le_card y).trans_eq ((relCard _ _).trans s)))
      (c'.bound.trans_eq e)
  have f (D : Edges V) (z : Match D M) (b : nu D = nu G) : ell D M = nu G + 1 := by
    have mx : MaxM D M := ⟨z,le_antisymm z.le (by omega)⟩
    have n : ¬ ∃ t, ∃ A, Aug D M A ∧ A.card = t := by
      rintro ⟨_,A,p,rfl⟩
      exact (Nat.lt_irrefl _) ((mx.localAt _).2 A p)
    rw [ell,dite_eq_right n,b]
  rw [f _ m (capNu hs c),f _ v rfl]

theorem capSpectrum (hs : Simple G) (c : Capped G X K h) (s t : ℕ) :
    (∃ M, Match G M ∧ M.card = s ∧ ell G M = t) ↔
    ∃ M, Match (trim G X K) M ∧ M.card = s ∧ ell (trim G X K) M = t := by
  constructor
  · rintro ⟨M,m,rfl,rfl⟩
    have b : Fits G (verts M) := by simpa using fitExtra hs m (U := ∅) (by simp)
    obtain ⟨p,u,d,_⟩ := packLocal hs c b
    have g := trimmed (m.move u) (by rw [relV]; exact d)
    exact ⟨_,g,relCard _ _,(capCost hs c g).trans (relCost m u)⟩
  rintro ⟨M,m,rfl,rfl⟩
  exact ⟨_,m.mono (filter_subset _ _),rfl,(capCost hs c m).symm⟩


theorem singleEdge (l : adj G x y) : Match G {{x,y}} := by
  refine ⟨singleton_subset_iff.mpr l.2,?_,?_⟩
  · simp [card_pair l.1]
  simp only [mem_singleton]
  grind

theorem exposedNo (len : 1 < ell G M) (a : x ∉ verts M) (b : y ∉ verts M) :
    ¬ adj G x y := by
  intro l
  have u : hit M {{x,y}} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e h
    obtain ⟨v,z,t,p⟩ := mem_filter.mp h
    have zM := memV.mpr ⟨e,v,t⟩
    simp [verts] at p
    rcases p with rfl | rfl
    · exact a zM
    exact b zM
  obtain ⟨B,r,m⟩ := extract (M := M) (singleEdge l) (by simp [u])
  exact (not_le.mpr len) (m.bound.trans (by simpa using card_le_card r))

theorem shortestSpur (m : Match G M) (a : Aug G M A) (len : A.card = ell G M)
    (xp : x ∉ verts M) (xa : x ∉ verts A) (l : adj G x y)
    (u : e ∈ A) (v : y ∈ e) (w : z ∈ e) (ne : z ≠ y) : z ∉ verts M := by
  intro zm
  let J := A.erase e
  let L : Edges V := {{x,y}}
  have left (b : V) (q : b ∈ e) : b ∉ verts J := by
    intro hb
    obtain ⟨f,i,j⟩ := memV.mp hb
    exact (mem_erase.mp i).1 (a.valid.uniq (mem_erase.mp i).2 u j q)
  have d : Disjoint (verts L) (verts J) := by
    apply disjoint_left.mpr
    intro b hb g
    simp [L,verts] at hb
    rcases hb with rfl|rfl
    · exact xa (vmono (erase_subset _ _) g)
    exact left _ v g
  have f := (singleEdge l).merge (a.valid.part (erase_subset e A)) d
  have sub : hit M (L ∪ J) ⊆ hit M A := by
    intro b t
    obtain ⟨i,j,k,r⟩ := mem_filter.mp t
    obtain ⟨g,q,p⟩ := memV.mp r
    refine mem_filter.mpr ⟨i,j,k,?_⟩
    rcases mem_union.mp q with q|q
    · simp [L] at q
      subst g
      simp at p
      rcases p with rfl|rfl
      · exact (xp (memV.mpr ⟨_,i,k⟩)).elim
      exact memV.mpr ⟨_,u,v⟩
    exact memV.mpr ⟨_,(mem_erase.mp q).2,p⟩
  have n : ({x,y} : Finset V) ∉ J :=
    fun g => xa (memV.mpr ⟨_,(mem_erase.mp g).2,by simp⟩)
  have eq : (L ∪ J).card = A.card := by
    have := card_pos.mpr (show A.Nonempty from ⟨_,u⟩)
    rw [show L = {{x,y}} from rfl,singleton_union,card_insert_of_notMem n,
      show J = A.erase e from rfl,card_erase_of_mem u]
    omega
  obtain ⟨B,o,r⟩ := extract f (M := M) ((card_le_card sub).trans_lt (a.gain.trans_eq eq.symm))
  have be := eq_of_subset_of_card_le o (eq.trans_le (len.trans_le r.bound))
  have same : hit M B = hit M A :=
    eq_of_subset_of_card_le ((hitMono o).trans sub) (le_of_eq (Nat.add_right_cancel
      (a.balance.symm.trans (eq.symm.trans ((congrArg Finset.card be.symm).trans r.balance)))))
  obtain ⟨b,i,j⟩ := memV.mp zm
  have hitz : b ∈ hit M A := mem_filter.mpr ⟨i,z,j,memV.mpr ⟨_,u,w⟩⟩
  rw [← same] at hitz
  have inc := r.closed m (memV.mpr ⟨_,hitz,j⟩)
  rw [be] at inc
  obtain ⟨g,q,p⟩ := memV.mp inc
  rcases mem_union.mp q with q|q
  · simp at q
    subst g
    simp [ne] at p
    exact xp (memV.mpr ⟨_,i,p ▸ j⟩)
  exact left z w (memV.mpr ⟨_,q,p⟩)

def tips (M A : Edges V) := A.filter fun e => ∃ z ∈ e, z ∉ verts M

theorem tipBound (m : Match G M) (a : Aug G M A) :
    (verts (tips M A) ∩ verts M).card ≤ 2 := by
  let J := tips M A
  have j : Match G J := a.valid.part (filter_subset _ _)
  have cov : verts J \ verts M ⊆ verts A \ verts M :=
    sdiff_subset_sdiff (vmono (filter_subset _ _)) Subset.rfl
  have low : J.card ≤ (verts J \ verts M).card := by
    have p : (↑J : Set (Finset V)).PairwiseDisjoint (fun e => e \ verts M) := by
      intro e he f hf ef
      exact disjoint_left.mpr fun _ k l =>
        ef (j.uniq he hf (mem_sdiff.mp k).1 (mem_sdiff.mp l).1)
    have q : verts J \ verts M = J.biUnion fun e => e \ verts M := by
      ext x
      simp only [mem_sdiff,memV,mem_biUnion]
      grind
    rw [q,card_biUnion p]
    calc
      _ = ∑ _e ∈ J, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro e h
        obtain ⟨_,z,i,u⟩ := mem_filter.mp h
        exact card_pos.mpr ⟨z,mem_sdiff.mpr ⟨i,u⟩⟩
  have x := card_sdiff_add_card_inter (verts J) (verts M)
  rw [j.count] at x
  have := (card_le_card cov).trans_eq (a.ends m)
  change (verts J ∩ verts M).card ≤ 2
  omega

theorem exposedSupport (m : Match G M) (l : M.card+1 = nu G)
    (b : best G (nu G) M ≤ h) (big : h+2 ≤ nu G) (all : verts G ⊆ X) :
    ∃ D U : Finset V, D ⊆ X ∧ D.card = X.card-2*nu G ∧ U.card ≤ 2*h+2 ∧
      ∀ x ∈ D, nb G x ⊆ U := by
  obtain ⟨A,a,q⟩ := shortest m (by omega)
  have o := overlapSum m (by omega)
  rw [l] at o
  have len : 1 < ell G M := by omega
  let D := X \ (verts M ∪ verts A)
  let U := (verts (tips M A) ∩ verts M) ∪ verts (M \ hit M A)
  have du : verts M ∪ verts A ⊆ X :=
    union_subset ((vmono m.sub).trans all) ((vmono a.valid.sub).trans all)
  have sz : (verts M ∪ verts A).card = 2*nu G := by
    rw [← union_sdiff_self_eq_union,card_union_of_disjoint disjoint_sdiff_self_right,
        m.count,a.ends m]
    omega
  have small : U.card ≤ 2*h+2 := by
    have u := card_union_le (verts (tips M A) ∩ verts M) (verts (M \ hit M A))
    rw [(m.part sdiff_subset).count,card_sdiff_of_subset (hitSub _ _)] at u
    have := a.balance
    have := tipBound m a
    exact u.trans (by omega)
  refine ⟨D,U,sdiff_subset,by rw [show D = _ from rfl,card_sdiff_of_subset du,sz],small,?_⟩
  intro x i y j
  obtain ⟨xm,xa⟩ := not_or.mp (mt mem_union.mpr (mem_sdiff.mp i).2)
  have xy := memNb.mp j
  have ym : y ∈ verts M := by_contra fun t => exposedNo len xm t xy
  by_cases ya : y ∈ verts A
  · obtain ⟨e,p,t⟩ := memV.mp ya
    obtain ⟨z,w,ne⟩ := exists_mem_ne (show 1 < e.card by rw [a.valid.two _ p]; decide) y
    have zn := shortestSpur m a q xm xa xy p t w ne
    exact mem_union_left _ (mem_inter.mpr ⟨memV.mpr ⟨_,mem_filter.mpr ⟨p,z,w,zn⟩,t⟩,ym⟩)
  obtain ⟨e,p,t⟩ := memV.mp ym
  exact mem_union_right _ (memV.mpr ⟨e,mem_sdiff.mpr ⟨p,fun u =>
    ya (a.closed m (memV.mpr ⟨_,u,t⟩))⟩,t⟩)

theorem maxSupport (all : verts G ⊆ X) :
    ∃ D U : Finset V, D ⊆ X ∧ D.card = X.card-2*nu G ∧ U.card = 2*nu G ∧
      ∀ x ∈ D, nb G x ⊆ U := by
  obtain ⟨F,f⟩ := maximum G
  have sz := f.count
  rw [f.size] at sz
  refine ⟨X \ verts F,verts F,sdiff_subset,?_,sz,?_⟩
  · rw [card_sdiff_of_subset ((vmono f.sub).trans all),sz]
  intro x p y q
  have t := memNb.mp q
  exact vmono sdiff_subset (freeNeighbor f (mem_sdiff.mp p).2 t.2 t.1)

def Limited (G : Edges V) (X : Finset V) (h : ℕ) :=
  ∀ N : Finset V, N.card ≤ 2*h+2 → (fiber G X N).card ≤ N.card+2

theorem typeCount (d : S ⊆ X) (small : U.card ≤ 2*h+2) (r : ∀ x ∈ S, nb G x ⊆ U)
    (c : Limited G X h) : S.card ≤ ∑ N ∈ U.powerset, (N.card+2) := by
  rw [card_eq_sum_card_fiberwise (f := nb G) (t := U.powerset)
    (fun x l => mem_powerset.mpr (r x l))]
  apply sum_le_sum
  intro N p
  exact (card_le_card (filter_subset_filter _ d)).trans (c N
    ((card_le_card (mem_powerset.mp p)).trans small))

theorem capacity (U : Finset V) :
    2 * (∑ N ∈ U.powerset, (N.card + 2)) = (U.card+4)*2^U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a S n ih =>
    have v : (∑ N ∈ S.powerset, ((insert a N).card+2)) =
        (∑ N ∈ S.powerset, (N.card+2)) + 2^S.card := by
      calc
        _ = ∑ N ∈ S.powerset, (N.card+2+1) := by
          apply sum_congr rfl
          intro N r
          rw [card_insert_of_notMem (fun h => n (mem_powerset.mp r h))]
        _ = _ := by simp [sum_add_distrib,card_powerset]
    rw [sum_powerset_insert n,v,card_insert_of_notMem n,pow_succ]
    rw [Nat.mul_add,Nat.mul_add,ih]
    ring

theorem supportOf (all : verts G ⊆ X) (m : Match G M) (l : M.card+1 = nu G)
    (b : best G (nu G) M ≤ h) :
    ∃ D U : Finset V, D ⊆ X ∧ D.card = X.card-2*nu G ∧ U.card ≤ 2*h+2 ∧
      ∀ x ∈ D, nb G x ⊆ U := by
  by_cases big : h+2 ≤ nu G
  · exact exposedSupport m l b big all
  obtain ⟨D,U,e,p,s,v⟩ := maxSupport all
  exact ⟨D,U,e,p,by omega,v⟩

theorem deficiency (all : verts G ⊆ X) (m : Match G M) (l : M.card+1 = nu G)
    (b : best G (nu G) M ≤ h) (c : Limited G X h) :
    X.card - 2*nu G ≤ (2*h+4)*2^(2*h+2) := by
  obtain ⟨D,U,e,p,s,v⟩ := supportOf all m l b
  rw [← p]
  apply (typeCount e s v c).trans
  calc
    _ ≤ ∑ _N ∈ U.powerset, (2*h+4) :=
      sum_le_sum fun _ i => by have := card_le_card (mem_powerset.mp i); omega
    _ ≤ _ := by
      rw [sum_const_nat (m := 2*h+4) (fun _ _ => rfl),card_powerset,Nat.mul_comm (2^U.card)]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) s)

theorem deficiency64 (all : verts G ⊆ X) (w : good G M) (c : Limited G X 1) :
    X.card - 2*nu G ≤ 64 := by
  obtain ⟨D,U,e,p,s,v⟩ := supportOf all w.1 w.2.1 w.2.2
  have b := typeCount e s v c
  have t := capacity U
  have u := Nat.mul_le_mul (Nat.add_le_add_right s 4) (Nat.pow_le_pow_right (by decide : 0 < 2) s)
  omega

theorem cappedDeficiency (c : Capped G X K 1) (all : verts G ⊆ X)
    (w : good (trim G X K) M) : K.card - 2*nu (trim G X K) ≤ 64 ∧
      K.card - 2*nu (trim G X K) ≤ 96 := by
  have a : verts (trim G X K) ⊆ K := by
    intro x l
    obtain ⟨e,p,t⟩ := memV.mp l
    obtain ⟨u,d⟩ := mem_filter.mp p
    exact by_contra fun n => disjoint_left.mp d t (mem_sdiff.mpr ⟨all (memV.mpr ⟨_,u,t⟩),n⟩)
  have b := deficiency64 a w (survivingCap c all)
  omega

end General
