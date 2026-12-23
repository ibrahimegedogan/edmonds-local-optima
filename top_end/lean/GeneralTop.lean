module
public import Overlap

@[expose] public section
noncomputable section
open Classical Finset
namespace TopEnd
variable {V : Type} {G M F A B U : Edges V} {e f : Finset V} {x y : V} {n r c : ℕ}

def forb (G : Edges V) := G.filter fun e => ¬Allowed G e

theorem forbLt (pos : 0 < nu G) : nu (forb G) < nu G := by
  obtain ⟨F,f⟩ := maximum (forb G)
  have m := f.toMatch.mono (show forb G ⊆ G from filter_subset _ _)
  rw [← f.size]
  refine lt_of_le_of_ne m.le fun eq => ?_
  obtain ⟨e,l⟩ := card_pos.mp (eq.symm ▸ pos : 0 < F.card)
  exact (mem_filter.mp (f.sub l)).2 ⟨_,⟨m,eq⟩,l⟩

theorem avoid (m : Match G M) : best G (nu G) M = 0 ↔ M ⊆ forb G := by
  constructor
  · intro z e a
    refine mem_filter.mpr ⟨m.sub a,?_⟩
    rintro ⟨F,k,w⟩
    have l := bestGe k.toMatch k.size M
    have b := card_pos.mpr (show (F ∩ M).Nonempty from ⟨e,mem_inter.mpr ⟨w,a⟩⟩)
    omega
  intro l
  apply Nat.eq_zero_of_le_zero
  apply bestLe
  intro F f s
  rw [show F ∩ M = ∅ from eq_empty_iff_forall_notMem.mpr (fun e a =>
    (mem_filter.mp (l (mem_inter.mp a).2)).2 ⟨_,⟨f,s⟩,(mem_inter.mp a).1⟩)]
  simp

theorem generalOne (pos : 0 < nu G) : R G = nu G ↔ nu (forb G) = nu G-1 := by
  have h := forbLt pos
  have b := Rle G
  rw [show R G = nu G ↔ nu G-1 < R G by omega,Riff]
  constructor
  · rintro ⟨M,m,s,t⟩
    have z := (test m s (by decide : 0 < 1) pos).mp t
    have k : Match (forb G) M := ⟨(avoid m).mp (by omega),m.two,m.uniq⟩
    have := k.le
    omega
  intro eq
  obtain ⟨F,f⟩ := maximum (forb G)
  have m := f.toMatch.mono (show forb G ⊆ G from filter_subset _ _)
  have s : F.card+1 = nu G := by rw [f.size]; omega
  exact ⟨_,m,s,(test m s (by decide : 0 < 1) pos).mpr (by rw [(avoid m).mpr f.sub])⟩

def active (G : Edges V) := G.filter fun e => Allowed G e ∧ ¬Forced G e
def fixed (G : Edges V) := G.filter (Forced G)

theorem maximumOverlap (G M : Edges V) : ∃ F, MaxM G F ∧ (F ∩ M).card = best G (nu G) M := by
  obtain ⟨F,k⟩ := maximum G
  obtain ⟨N,q,u⟩ := exists_max_image ((matchings G).filter fun T => T.card = nu G)
    (fun T => (T ∩ M).card) ⟨_,mem_filter.mpr ⟨memM.mpr k.toMatch,k.size⟩⟩
  obtain ⟨t,d⟩ := mem_filter.mp q
  exact ⟨_,⟨memM.mp t,d⟩,le_antisymm (bestGe (memM.mp t) d M)
    (bestLe fun Z z s => u _ (mem_filter.mpr ⟨memM.mpr z,s⟩))⟩

theorem addPoint (k : MaxM G F) (j : A ⊆ active G) (l : U ⊆ fixed G ∪ forb G) :
    (F ∩ (A ∪ U)).card = (F ∩ A).card + (U ∩ fixed G).card := by
  have eq : F ∩ (A ∪ U) = (F ∩ A) ∪ (U ∩ fixed G) := by
    ext x
    simp only [mem_inter,mem_union]
    have a : x ∈ fixed G → x ∈ F := fun h => (mem_filter.mp h).2 _ k
    have b : x ∈ U → x ∈ F → x ∈ fixed G := fun h z => (mem_union.mp (l h)).resolve_right
      fun u => (mem_filter.mp u).2 ⟨_,k,z⟩
    tauto
  rw [eq,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ a b =>
    (mem_filter.mp (j (mem_inter.mp a).2)).2.2 (mem_filter.mp (mem_inter.mp b).2).2

theorem additivity (j : A ⊆ active G) (l : U ⊆ fixed G ∪ forb G) :
    best G (nu G) (A ∪ U) = best G (nu G) A + (U ∩ fixed G).card := by
  obtain ⟨F,k,t⟩ := maximumOverlap G A
  obtain ⟨B,b,s⟩ := maximumOverlap G (A ∪ U)
  have v := bestGe k.toMatch k.size (A ∪ U)
  rw [addPoint k j l,t] at v
  have w := bestGe b.toMatch b.size A
  rw [addPoint b j l] at s
  omega

theorem meetsCore (k : MaxM G F) (h : e ∈ active G) :
    ∃ x ∈ e, x ∈ verts (F \ fixed G) := by
  obtain ⟨u,⟨P,p,l⟩,n⟩ := mem_filter.mp h
  by_contra! ne
  have d : Disjoint e (verts F) := by
    apply disjoint_left.mpr
    intro x a b
    obtain ⟨f,i,y⟩ := memV.mp b
    have z : f ∈ fixed G := by
      by_contra w
      exact ne x a (memV.mpr ⟨_,mem_sdiff.mpr ⟨i,w⟩,y⟩)
    exact n ((p.uniq ((mem_filter.mp z).2 P p) l y a) ▸ (mem_filter.mp z).2)
  have t := ((p.part (singleton_subset_iff.mpr l)).merge k.toMatch
    (by simpa [verts] using d)).le
  have no : e ∉ F := by
    obtain ⟨x,w⟩ := card_pos.mp (show 0 < e.card by rw [p.two _ l]; decide)
    exact fun a => disjoint_left.mp d w (memV.mpr ⟨_,a,w⟩)
  rw [singleton_union,card_insert_of_notMem no,k.size] at t
  omega

theorem freeNeighbor (k : MaxM G F) (hx : x ∉ verts F) (h : {x,y} ∈ G) (ne : x ≠ y) :
    y ∈ verts (F \ fixed G) := by
  have m : Match G {{x,y}} := by
    refine ⟨singleton_subset_iff.mpr h,?_,?_⟩
    · simp [card_pair ne]
    simp only [mem_singleton]
    grind
  have ex : y ∈ verts F := by
    by_contra bad
    have t := (m.merge k.toMatch (by simp [verts,disjoint_left] at hx bad ⊢; grind)).le
    have z : ({x,y} : Finset V) ∉ F := fun a => hx (memV.mpr ⟨_,a,by simp⟩)
    rw [singleton_union,card_insert_of_notMem z,k.size] at t
    omega
  obtain ⟨e,i,j⟩ := memV.mp ex
  have dis : Disjoint (verts {{x,y}}) (verts (F.erase e)) := by
    apply disjoint_left.mpr
    intro z l r
    simp [verts] at l
    rcases l with rfl|rfl
    · exact hx (vmono (erase_subset _ _) r)
    obtain ⟨f,q,u⟩ := memV.mp r
    exact (mem_erase.mp q).1 (k.uniq (mem_erase.mp q).2 i u j)
  have w := m.merge (k.part (erase_subset e F)) dis
  have a : ({x,y} : Finset V) ∉ F := fun b => hx (memV.mpr ⟨_,b,by simp⟩)
  have no : ({x,y} : Finset V) ∉ F.erase e := fun b => a (mem_erase.mp b).2
  have mx : MaxM G ({{x,y}} ∪ F.erase e) := by
    refine ⟨w,?_⟩
    rw [singleton_union,card_insert_of_notMem no,card_erase_of_mem i,← k.size]
    have := card_pos.mpr (show F.Nonempty from ⟨_,i⟩)
    omega
  refine memV.mpr ⟨_,mem_sdiff.mpr ⟨i,fun t => ?_⟩,j⟩
  have eq := (mem_filter.mp t).2 _ mx
  simp at eq
  exact a (eq ▸ i)

end TopEnd
