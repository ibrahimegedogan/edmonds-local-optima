module
public import GeneralTop
public import Mathlib.Logic.Equiv.Basic

@[expose] public section
noncomputable section
open Classical Finset
namespace TopEnd
variable {V : Type} {G M F A B U : Edges V} {e f : Finset V} {x y : V} {n r c : ℕ}

variable {p : Equiv.Perm V} {P K T : Finset V}

def relabel (p : Equiv.Perm V) (G : Edges V) := G.image (image p)

theorem relCard (p : Equiv.Perm V) (G : Edges V) : (relabel p G).card = G.card :=
  card_image_of_injective _ (image_injective p.injective)

theorem relV (p : Equiv.Perm V) (M : Edges V) : verts (relabel p M) = (verts M).image p := by
  ext i
  simp only [memV,relabel,mem_image]
  constructor
  · rintro ⟨_,⟨e,l,rfl⟩,u⟩
    obtain ⟨x,h,rfl⟩ := mem_image.mp u
    exact ⟨x,⟨e,l,h⟩,rfl⟩
  rintro ⟨x,l,rfl⟩
  obtain ⟨e,h,r⟩ := l
  exact ⟨_,⟨e,h,rfl⟩,mem_image_of_mem p r⟩

theorem Match.move (m : Match G M) (u : relabel p G = G) : Match G (relabel p M) := by
  constructor
  · exact (image_mono _ m.sub : relabel p M ⊆ relabel p G).trans u.subset
  · intro e z
    obtain ⟨e,h,rfl⟩ := mem_image.mp z
    rw [card_image_of_injective _ p.injective,m.two e h]
  intro e f x l r a b
  obtain ⟨g,h,rfl⟩ := mem_image.mp l
  obtain ⟨j,k,rfl⟩ := mem_image.mp r
  obtain ⟨v,w,rfl⟩ := mem_image.mp a
  obtain ⟨y,t,s⟩ := mem_image.mp b
  exact congrArg (image p) (m.uniq h k w (p.injective s ▸ t))

theorem relInv (p : Equiv.Perm V) (G : Edges V) : relabel p.symm (relabel p G) = G := by
  have eq : (image p.symm) ∘ (image p) = id := by
    funext x
    simp [image_image,Function.comp_def]
  simp [relabel,image_image,eq]

theorem relBest (u : relabel p G = G) (M : Edges V) (s : ℕ) :
    best G s (relabel p M) = best G s M := by
  apply le_antisymm
  · apply bestLe
    intro F f t
    have i := relInv p G
    rw [u] at i
    have a := bestGe (f.move i) ((relCard _ _).trans t) M
    have e : relabel p.symm (F ∩ relabel p M) = relabel p.symm F ∩ M := by
      change (F ∩ relabel p M).image (image p.symm) = _
      rw [image_inter _ _ (image_injective p.symm.injective)]
      exact congrArg (fun K => relabel p.symm F ∩ K) (relInv p M)
    rw [← e,relCard] at a
    exact a
  apply bestLe
  intro F f t
  have a := bestGe (f.move u) ((relCard _ _).trans t) (relabel p M)
  rw [show relabel p F ∩ relabel p M = relabel p (F ∩ M) from
    (image_inter _ _ (image_injective p.injective)).symm,relCard] at a
  exact a

def Independent (G : Edges V) (P : Finset V) := ∀ e ∈ G, (e ∩ P).card ≤ 1

theorem useBound (m : Match G M) (h : Independent G P) : (verts M ∩ P).card ≤ M.card := by
  have eq : verts M ∩ P = M.biUnion (fun e => e ∩ P) := by
    ext x
    simp only [mem_inter,memV,mem_biUnion]
    grind
  rw [eq]
  exact card_biUnion_le.trans ((sum_le_sum (s := M) (fun e l => h e (m.sub l))).trans (by simp))

def adj (G : Edges V) (x y : V) := x ≠ y ∧ ({x,y} : Finset V) ∈ G
def Simple (G : Edges V) := ∀ e ∈ G, e.card = 2

theorem twins (s : Simple G) (same : ∀ z, adj G x z ↔ adj G y z) :
    relabel (Equiv.swap x y) G = G := by
  let p := Equiv.swap x y
  have t (a b : V) : adj G a b ↔ adj G b a := by
    simp [adj,Finset.pair_comm,eq_comm]
  have row (a b : V) : adj G (p a) b ↔ adj G a b := by
    by_cases i : a = x
    · subst a; simpa [p] using (same b).symm
    by_cases j : a = y
    · subst a; simpa [p] using same b
    rw [show p a = a from Equiv.swap_apply_of_ne_of_ne i j]
  apply eq_of_subset_of_card_le _ (relCard p G).ge
  intro e h
  obtain ⟨f,l,rfl⟩ := mem_image.mp h
  obtain ⟨a,b,n,rfl⟩ := card_eq_two.mp (s f l)
  have g := (row a (p b)).mpr ((t _ _).mpr ((row b a).mpr ((t a b).mp ⟨n,l⟩)))
  simpa [p] using g.2

structure Keep (G : Edges V) (P K : Finset V) (t : ℕ) : Prop where
  simple : Simple G
  reps : ∀ x ∈ P \ K, ∃ W ⊆ P ∩ K, t ≤ W.card ∧ ∀ y ∈ W, ∀ z, adj G x z ↔ adj G y z

theorem pack {T : Finset V} (k : Keep G P K n) (b : (T ∩ P).card ≤ n) :
    ∃ p, relabel p G = G ∧ Disjoint (T.image p) (P \ K) ∧
      ∀ x ∈ T, x ∉ P \ K → p x = x := by
  by_cases z : Disjoint T (P \ K)
  · exact ⟨Equiv.refl _,by simp [relabel,show (image (id : V → V)) = id from by ext; simp],by simpa using z,fun _ _ _ => rfl⟩
  obtain ⟨a,l,h⟩ := not_disjoint_iff.mp z
  obtain ⟨W,u,v,r⟩ := k.reps a h
  have sub : ¬ W ⊆ T := by
    intro w
    have g := card_lt_card ((ssubset_iff_of_subset (subset_inter w (u.trans inter_subset_left))).mpr
      ⟨a,mem_inter.mpr ⟨l,(mem_sdiff.mp h).1⟩,fun j => (mem_sdiff.mp h).2 (mem_inter.mp (u j)).2⟩)
    omega
  obtain ⟨y,i,j⟩ := not_subset.mp sub
  let q := Equiv.swap a y
  have perm := twins k.simple (r y i)
  have desc (x) (hx : x ∈ T) (bad : q x ∈ P \ K) : q x = x ∧ x ≠ a := by
    have yn : x ≠ y := fun e => j (e ▸ hx)
    have an : x ≠ a := by
      rintro rfl
      have eq : q x = y := Equiv.swap_apply_left _ _
      exact (mem_sdiff.mp bad).2 (eq.symm ▸ (mem_inter.mp (u i)).2)
    exact ⟨Equiv.swap_apply_of_ne_of_ne an yn,an⟩
  have small : ((T.image q) ∩ (P \ K)).card < (T ∩ (P \ K)).card := by
    apply card_lt_card
    have g : (T.image q) ∩ (P \ K) ⊆ (T ∩ (P \ K)).erase a := by
      intro x hx
      obtain ⟨m,n⟩ := mem_inter.mp hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp m
      obtain ⟨e,f⟩ := desc w hw n
      rw [e] at n ⊢
      exact mem_erase.mpr ⟨f,mem_inter.mpr ⟨hw,n⟩⟩
    exact lt_of_le_of_lt g (erase_ssubset (mem_inter.mpr ⟨l,h⟩))
  have size : (T.image q ∩ P).card ≤ n := by
    have g : T.image q ∩ P ⊆ (T ∩ P).image q := by
      intro x hx
      obtain ⟨m,n⟩ := mem_inter.mp hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp m
      refine mem_image_of_mem _ (mem_inter.mpr ⟨hw,?_⟩)
      by_cases ha : w = a
      · exact ha.symm ▸ (mem_sdiff.mp h).1
      rwa [show q w = w from Equiv.swap_apply_of_ne_of_ne ha (fun e => j (e ▸ hw))] at n
    exact (card_le_card g).trans (card_image_le.trans b)
  obtain ⟨p,auto,d,stay⟩ := pack k size
  refine ⟨q.trans p,?_,?_,?_⟩
  · have eq : relabel (q.trans p) G = relabel p (relabel q G) := by
      simp [relabel,image_image,Function.comp_def]
    rw [eq,show relabel q G = G from perm,auto]
  · simpa [image_image,Function.comp_def] using d
  intro x hx good
  have fix : q x = x := Equiv.swap_apply_of_ne_of_ne (fun e => good (e.symm ▸ h))
    (fun e => j (e ▸ hx))
  exact (stay _ (mem_image_of_mem q hx) (by rwa [fix])).trans fix
termination_by (T ∩ (P \ K)).card

end TopEnd
