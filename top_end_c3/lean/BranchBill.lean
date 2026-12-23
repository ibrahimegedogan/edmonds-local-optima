module
public import BranchMetric

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}
variable {w zt : Finset V → ℚ} {pot : V → ℚ} {r : ℚ}
  {s t : Finset V → ℚ}

def net (L : Edges V) (pot : V → ℚ) (zt : Finset V → ℚ) (e : Finset V) :=
  (∑ i ∈ e, pot i) - loadCut L zt e

def toll (M : Edges V) (zt : Finset V → ℚ) (S : Finset V) :=
  zt S * ((boundary M S).card : ℚ)

theorem netGe (d : Dual G X L w pot zt) (i : e ∈ G) : w e ≤ net L pot zt e :=
  sub_nonneg.mp (d.2 _ i).2

theorem endpointBill (d : Dual G X L w pot zt) (u : U ⊆ X) (rim : AtRim L X U zt t)
    (low : IsLow L pot zt h X t) (i : x ∈ U) (j : y ∈ X \ U) (a : adj G x y) :
    |pot x - loadCut (branchCuts L X U) zt {x,y}| ≤ h := by
  obtain ⟨eq,r⟩ := cropLoad d rim i j a.1
  rw [eq]
  apply abs_le.mpr
  refine ⟨?_,low _ (u i)⟩
  have v := adjustedEdge d a r
  have b := low _ (mem_sdiff.mp j).1
  unfold adjusted at v b
  linarith [(d.2 _ a.2).1]

theorem branchBill (d : Dual G X L w pot zt) (u : U ⊆ X) (rim : AtRim L X U zt t)
    (low : IsLow L pot zt h X t) (m : Match G M) (v : verts M ⊆ X) :
    |(∑ i ∈ verts M ∩ U, pot i) - (∑ S ∈ branchCuts L X U, toll M zt S) -
      (∑ e ∈ inside M U, net L pot zt e)| ≤ (boundary M U).card * (h : ℚ) := by
  let f (i : V) := if i ∈ U then pot i else 0
  let pay (e : Finset V) := (∑ i ∈ e, f i) - loadCut (branchCuts L X U) zt e -
    (if e ⊆ U then net L pot zt e else 0)
  let cap (e : Finset V) : ℚ := if crosses U e then h else 0
  have cost (e) (j : e ∈ M) : |pay e| ≤ cap e := by
    have cnt := m.two _ j
    have sub : e ⊆ X := fun _ i => v (memV.mpr ⟨_,j,i⟩)
    by_cases b : e ⊆ U
    · have eq : (∑ i ∈ e, f i) = ∑ i ∈ e, pot i :=
        sum_congr rfl fun _ k => ite_eq_left (b k)
      have nc : ¬crosses U e := fun a => crossesOutside cnt a b
      simp [pay,cap,eq,b,nc,net,loadInternal rim cnt b]
    by_cases c : crosses U e
    · obtain ⟨x,i,y,k,a,rfl⟩ := crossPairIn m.two (mem_filter.mpr ⟨j,c⟩)
      have p := endpointBill d u rim low i (mem_sdiff.mpr ⟨sub (by simp),k⟩) (show adj G x y from
        ⟨a.1,m.sub a.2⟩)
      simpa only [pay,cap,ite_eq_right b,ite_eq_left c,sub_zero,
        sum_insert (show x ∉ ({y} : Finset V) by simp [a.1]),sum_singleton,f,ite_eq_left i,
        ite_eq_right k,add_zero] using p
    have out : e ⊆ X \ U := fun _ k => mem_sdiff.mpr ⟨sub k,fun a =>
      c ((crossOrInside cnt k a).resolve_left b)⟩
    have eq : (∑ i ∈ e, f i) = 0 := sum_eq_zero fun _ k => ite_eq_right (mem_sdiff.mp (out k)).2
    simp [pay,cap,eq,b,c,loadExternal rim cnt out]
  have eq : (∑ e ∈ M, pay e) = (∑ i ∈ verts M ∩ U, pot i) -
      (∑ S ∈ branchCuts L X U, toll M zt S) - (∑ e ∈ inside M U, net L pot zt e) := by
    unfold pay
    rw [sum_sub_distrib,sum_sub_distrib,verticesSum m,totalLoad,← sum_filter]
    simp only [toll,← sum_filter,filter_mem_eq_inter,inside]
  have eq' : (∑ e ∈ M, cap e) = (boundary M U).card * (h : ℚ) := by
    unfold cap
    rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
  rw [← eq,← eq']
  refine abs_le.mpr ⟨?_,sum_le_sum fun _ j => (abs_le.mp (cost _ j)).2⟩
  rw [← sum_neg_distrib]
  exact sum_le_sum fun _ j => (abs_le.mp (cost _ j)).1

theorem oddToll (d : Dual G X L w pot zt) (f : PM G X F) (q : S ∈ L) :
    zt S ≤ toll F zt S := by
  obtain ⟨s,o,n⟩ := d.1 _ q
  have a := oddBoundary f s o
  exact le_mul_of_one_le_right n (by exact_mod_cast (by omega : 1 ≤ (boundary F S).card))

theorem branchLower (d : Dual G X L w pot zt) (u : U ⊆ X) (rim : AtRim L X U zt t)
    (low : IsLow L pot zt h X t) (f : PM G X F) (one : (boundary F U).card = 1) :
    (∑ S ∈ branchCuts L X U, zt S) - h ≤ ∑ i ∈ U, pot i := by
  have a := (abs_le.mp (branchBill d u rim low f.1 f.2.subset)).1
  rw [f.2,inter_eq_right.mpr u,one,Nat.cast_one,one_mul] at a
  have b : 0 ≤ ∑ e ∈ inside F U, net L pot zt e := by
    apply sum_nonneg
    intro e i
    have k := f.1.sub (mem_filter.mp i).1
    exact (d.2 _ k).1.trans (netGe d k)
  have c := sum_le_sum (s := branchCuts L X U) (fun S q => oddToll d f (mem_filter.mp q).1)
  linarith

end C3
