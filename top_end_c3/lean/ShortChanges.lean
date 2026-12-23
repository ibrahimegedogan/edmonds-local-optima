module
public import StripGraph

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

def Resistant (G : Edges V) (X : Finset V) (M : Edges V) :=
  ∀ F, PM G X F → 3 ≤ (M \ F).card

theorem perfectNumber (v : verts G ⊆ X) (p : HasPM G X) :
    X.card = 2 * nu G ∧ ∀ F, MaxM G F ↔ PM G X F := by
  have eq : inside G X = G := filter_true_of_mem fun _ i _ t => v (memV.mpr ⟨_,i,t⟩)
  have q : ∀ F, MaxM G F ↔ PM G X F := fun F => by
    exact ⟨fun m => maxPM (by rwa [eq]) p,fun f => by have w := pmMax f; rwa [eq] at w⟩
  obtain ⟨M,m⟩ := maximum G
  exact ⟨by rw [← ((q M).mp m).2,m.count,m.size],q⟩

theorem dropThree (v : verts G ⊆ X) (p : HasPM G X) (big : 4 ≤ nu G) :
    beta G 3 < nu G ↔ ∃ M x y, x ∈ X ∧ y ∈ X ∧ x ≠ y ∧ PM G (X \ {x,y}) M ∧ Resistant G X M := by
  obtain ⟨n,q⟩ := perfectNumber v p
  have l := dropIff (G := G) (c := nu G - 3) (by omega) (by omega)
  rw [show nu G - (nu G - 3) = 3 by omega] at l
  rw [l]
  constructor
  · rintro ⟨M,m,s,t⟩
    have sub := (vmono m.sub).trans v
    have holes : (X \ verts M).card = 2 := by rw [card_sdiff_of_subset sub,m.count]; omega
    obtain ⟨x,y,d,e⟩ := card_eq_two.mp holes
    have a : ({x,y} : Finset V) ⊆ X := e ▸ (sdiff_subset : X \ verts M ⊆ X)
    refine ⟨M,x,y,a (mem_insert_self _ _),a (by simp),d,by rw [← e]; exact matchHoles v m,?_⟩
    intro F f
    have h := (q _).mpr f
    have b := (bestGe h.toMatch h.size M).trans t
    have c := card_sdiff_add_card_inter M F
    rw [inter_comm] at c
    omega
  rintro ⟨M,x,y,i,j,d,m,t⟩
  have a := m.1.count
  rw [m.2,card_sdiff_of_subset (show ({x,y} : Finset V) ⊆ X by simp [insert_subset_iff,i,j]),
    card_pair d] at a
  refine ⟨M,m.1,by omega,bestLe ?_⟩
  intro F f b
  have h := t _ ((q _).mp ⟨f,b⟩)
  have c := card_sdiff_add_card_inter M F
  rw [inter_comm] at c
  omega

theorem noPatch (s : Z ⊆ X) (m : PM G (X \ Z) M) (t : Resistant G X M)
    (a : A ⊆ M) (small : A.card ≤ 2) : ¬HasPM G (Z ∪ verts A) := by
  rintro ⟨F,f⟩
  have sub := (vmono a).trans m.2.subset
  have d : Disjoint (verts (M \ A)) (Z ∪ verts A) := by
    rw [complementVerts m.1 a,m.2]
    apply disjoint_left.mpr
    simp only [mem_union,mem_sdiff]
    tauto
  have eq : verts (M \ A) ∪ (Z ∪ verts A) = X := by
    rw [complementVerts m.1 a,m.2]
    ext x
    simp only [mem_union,mem_sdiff]
    grind
  have pm := joinPM (show PM G (verts (M \ A)) (M \ A) from ⟨m.1.part sdiff_subset,rfl⟩) f d
  rw [eq] at pm
  have k : M \ ((M \ A) ∪ F) ⊆ A := by
    intro e i
    simp only [mem_union,mem_sdiff] at i
    tauto
  have := (t _ pm).trans ((card_le_card k).trans small)
  omega

theorem edgeDist (m : Match G M) (i : e ∈ M) (j : f ∈ M) (n : e ≠ f) :
    Disjoint e f := disjoint_left.mpr fun _ a b => n (m.uniq i j a b)

theorem noFirst (i : x ∈ X) (j : y ∈ X) (m : PM G (X \ {x,y}) M)
    (t : Resistant G X M) : ¬adj G x y := by
  intro e
  apply noPatch (by simp [insert_subset_iff,i,j]) m t (empty_subset _) (by simp)
  rw [show verts (∅ : Edges V) = ∅ by simp [verts],union_empty]
  exact ⟨_,pmInsert (M := ∅) e (by simp) (by simp) (by simp [PM,blank,verts])⟩

theorem noSecond (i : x ∈ X) (j : y ∈ X) (m : PM G (X \ {x,y}) M)
    (t : Resistant G X M) (xy : x ≠ y) (l : {a,b} ∈ M) (p : adj G x a) (q : adj G b y) : False := by
  have d : Disjoint ({a,b} : Finset V) {x,y} := by
    apply disjoint_left.mpr
    exact fun _ h => (mem_sdiff.mp (m.2.subset (memV.mpr ⟨_,l,h⟩))).2
  have n : a ≠ b := by
    intro r
    have := m.1.two _ l
    simp [r] at this
  apply noPatch (by simp [insert_subset_iff,i,j]) m t (singleton_subset_iff.mpr l) (by simp)
  rw [show verts ({{a,b}} : Edges V) = {a,b} by simp [verts]]
  have h := d
  simp at h
  have eq : (({x,y} : Finset V) ∪ {a,b}) \ {x,a} = {b,y} := by
    ext z
    simp only [mem_union,mem_sdiff,mem_insert,mem_singleton]
    grind
  refine ⟨_,pmInsert (M := insert {b,y} ∅) p (by simp) (by simp) ?_⟩
  rw [eq]
  exact pmInsert q (by simp) (by simp) (by simp [PM,blank,verts])

end C3
