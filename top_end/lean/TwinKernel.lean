module
public import Relabel

@[expose] public section
noncomputable section
open Classical Finset
namespace TopEnd
variable {V : Type} {G M F A B U : Edges V} {e f : Finset V} {x y : V} {n r c : ℕ}

variable {P K : Finset V}

def trim (G : Edges V) (P K : Finset V) := G.filter fun e => Disjoint e (P \ K)

theorem trimmed (m : Match G M) (d : Disjoint (verts M) (P \ K)) : Match (trim G P K) M :=
  ⟨fun _ i => mem_filter.mpr ⟨m.sub i,disjoint_left.mpr
    fun _ l => disjoint_left.mp d (memV.mpr ⟨_,i,l⟩)⟩,m.two,m.uniq⟩

theorem stays (m : Match (trim G P K) M) : Disjoint (verts M) (P \ K) := by
  apply disjoint_left.mpr
  intro x h
  obtain ⟨e,i,j⟩ := memV.mp h
  exact disjoint_left.mp (mem_filter.mp (m.sub i)).2 j

theorem relCost {p : Equiv.Perm V} (m : Match G M) (u : relabel p G = G) :
    ell G (relabel p M) = ell G M := by
  have aux (A : Edges V) (v : MaxM G A) : ell G A = nu G + 1 := by
    have n : ¬ ∃ t, ∃ B, Aug G A B ∧ B.card = t := by
      rintro ⟨t,B,w,rfl⟩
      exact (Nat.lt_irrefl _) ((v.localAt B.card).2 B w)
    rw [ell,dite_eq_right n]
  by_cases l : M.card < nu G
  · rw [overlap (m.move u) (by rw [relCard]; exact l),overlap m l,relCard,relBest u]
  have z := le_antisymm m.le (le_of_not_gt l)
  rw [aux _ ⟨m,z⟩,aux _ ⟨m.move u,(relCard _ _).trans z⟩]

theorem kernelNu (h : Independent G P) (k : Keep G P K (nu G + 2)) :
    nu (trim G P K) = nu G := by
  obtain ⟨M,m⟩ := maximum G
  obtain ⟨F,f⟩ := maximum (trim G P K)
  have b := useBound m.toMatch h
  rw [m.size] at b
  obtain ⟨p,a,t,_⟩ := pack k (b.trans (by omega))
  have z := (trimmed (m.toMatch.move a) (by rw [relV]; exact t)).le
  rw [relCard,m.size] at z
  exact le_antisymm (f.size.symm.trans_le (f.toMatch.mono (filter_subset _ _)).le) z

theorem kernelCost (h : Independent G P) (k : Keep G P K (nu G + 2))
    (m : Match (trim G P K) M) : ell (trim G P K) M = ell G M := by
  have v : Match G M := m.mono (filter_subset _ _)
  by_cases l : M.card < nu G
  · obtain ⟨A,a,s⟩ := shortest v l
    have b : ((verts M ∪ verts A) ∩ P).card ≤ nu G + 2 := by
      have sub : (verts M ∪ verts A) ∩ P ⊆ (verts M ∩ P) ∪ (verts A \ verts M) := by
        intro x
        simp only [mem_union,mem_inter,mem_sdiff]
        tauto
      exact (card_le_card sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add ((useBound v h).trans v.le) (a.ends v).le))
    obtain ⟨p,u,d,fix⟩ := pack k b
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
    obtain ⟨C,c,e⟩ := shortest m (by rw [kernelNu h k]; exact l)
    have c' : Aug G M C := ⟨c.valid.mono (filter_subset _ _),c.gain,c.minimal⟩
    exact le_antisymm (t.bound.trans ((card_le_card y).trans_eq ((relCard _ _).trans s)))
      (c'.bound.trans_eq e)
  have f (D : Edges V) (z : Match D M) (b : nu D = nu G) : ell D M = nu G + 1 := by
    have mx : MaxM D M := ⟨z,le_antisymm z.le (by omega)⟩
    have n : ¬ ∃ t, ∃ A, Aug D M A ∧ A.card = t := by
      rintro ⟨_,A,p,rfl⟩
      exact (Nat.lt_irrefl _) ((mx.localAt _).2 A p)
    rw [ell,dite_eq_right n,b]
  rw [f _ m (kernelNu h k),f _ v rfl]

theorem twinKernel (h : Independent G P) (k : Keep G P K (nu G + 2)) (s t : ℕ) :
    (∃ M, Match G M ∧ M.card = s ∧ ell G M = t) ↔
    ∃ M, Match (trim G P K) M ∧ M.card = s ∧ ell (trim G P K) M = t := by
  constructor
  · rintro ⟨M,m,rfl,rfl⟩
    obtain ⟨p,u,d,_⟩ := pack k (((useBound m h).trans m.le).trans (by omega))
    have g := trimmed (m.move u) (by rw [relV]; exact d)
    exact ⟨_,g,relCard _ _,(kernelCost h k g).trans (relCost m u)⟩
  rintro ⟨M,m,rfl,rfl⟩
  exact ⟨_,m.mono (filter_subset _ _),rfl,(kernelCost h k m).symm⟩

theorem coreUse (s : Simple G) (f : MaxM G F) (free : ∀ x ∈ P, x ∉ verts F)
    (m : Match G M) : (verts M ∩ P).card ≤ (verts (F \ fixed G)).card := by
  let J := M.filter fun e => ∃ x ∈ e, x ∈ P
  have j : Match G J := m.part (filter_subset _ _)
  let S := verts (F \ fixed G)
  have vs : verts J ⊆ (verts J ∩ P) ∪ S := by
    intro x a
    by_cases z : x ∈ P
    · exact mem_union_left _ (mem_inter.mpr ⟨a,z⟩)
    obtain ⟨e,i,l⟩ := memV.mp a
    obtain ⟨_,y,b,c⟩ := mem_filter.mp i
    have ne : y ≠ x := fun e => z (e ▸ c)
    have eq : ({y,x} : Finset V) = e := eq_of_subset_of_card_le
      (by simp [insert_subset_iff,b,l]) (by rw [s _ (j.sub i),card_pair ne])
    exact mem_union_right _ (freeNeighbor f (free y c) (eq.symm ▸ j.sub i) ne)
  have ind : Independent G P := by
    intro e l
    by_contra! bad
    obtain ⟨a,t⟩ := card_pos.mp (show 0 < (e ∩ P).card by omega)
    obtain ⟨b,r,w⟩ := exists_mem_ne bad a
    obtain ⟨i,y⟩ := mem_inter.mp t
    obtain ⟨z,q⟩ := mem_inter.mp r
    have eq : ({b,a} : Finset V) = e := eq_of_subset_of_card_le (by simp [insert_subset_iff,i,z])
      (by rw [s e l,card_pair w])
    exact free a y (vmono sdiff_subset (freeNeighbor f (free b q) (eq.symm ▸ l) w))
  have b := (card_le_card vs).trans (card_union_le _ _)
  rw [j.count] at b
  have a := useBound j ind
  have sub : verts M ∩ P ⊆ verts J ∩ P := by
    intro x t
    obtain ⟨l,r⟩ := mem_inter.mp t
    obtain ⟨e,g,z⟩ := memV.mp l
    exact mem_inter.mpr ⟨memV.mpr ⟨e,mem_filter.mpr ⟨g,x,z,r⟩,z⟩,r⟩
  exact (card_le_card sub).trans (show (verts J ∩ P).card ≤ S.card by omega)

theorem coreRepresentatives (f : MaxM G F) (free : ∀ x ∈ P, x ∉ verts F)
    (k : Keep G P K (verts (F \ fixed G)).card) (h : ℕ) :
    (∃ M, Match G M ∧ M.card+1 = nu G ∧ best G (nu G) M ≤ h) ↔
    ∃ M, Match G M ∧ M.card+1 = nu G ∧ best G (nu G) M ≤ h ∧ Disjoint (verts M) (P \ K) := by
  constructor
  · rintro ⟨M,m,l,t⟩
    obtain ⟨p,a,d,_⟩ := pack k (coreUse k.simple f free m)
    exact ⟨_,m.move a,by rw [relCard,l],by rw [relBest a]; exact t,by rw [relV]; exact d⟩
  rintro ⟨M,m,l,t,_⟩
  exact ⟨M,m,l,t⟩

end TopEnd
