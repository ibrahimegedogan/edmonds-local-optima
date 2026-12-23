module
public import BoundedSearch

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

def deficitLimit (h : ℕ) := (2*h+4)*2^(2*h+2)

theorem cappedSearch (g : Simple G) (v : verts G ⊆ X) (cp : 1 ≤ c) (cn : c ≤ nu G)
    (p : Capped G X K (c-1)) :
    beta G (nu G-c) < nu G ↔
      K.card-2*nu G ≤ deficitLimit (c-1) ∧
      BoundedSearch (trim G X K) K (deficitLimit (c-1)) (c-1) := by
  have t : Simple (trim G X K) := fun _ i => g _ (mem_filter.mp i).1
  rw [cappedDrop g v cp cn p]
  refine and_congr_right fun cap => ⟨?_,searchSound t (capInside v K)⟩
  rintro ⟨_,w⟩
  rw [← capNu g p] at cap
  exact searchComplete t (capInside v K) cap w

theorem smallCap (s : Simple G) (v : verts G ⊆ X) (small : nu G < 2*c-1)
    (p : Capped G X K (nu G)) : K.card ≤ kernelSize (2*c) := by
  have insideK := capInside v K
  have eq := capNu s p
  obtain ⟨D,U,sub,sz,us,nbr⟩ := maxSupport insideK
  rw [eq] at sz us
  have bound := typeCount sub (h := nu G) (by omega : U.card ≤ 2*nu G+2)
    nbr (survivingCap p v)
  have count : D.card ≤ (2*nu G+2)*2^(2*nu G) := by
    apply bound.trans
    calc
      _ ≤ ∑ _N ∈ U.powerset, (2*nu G+2) := sum_le_sum fun _ i =>
        Nat.add_le_add_right ((card_le_card (mem_powerset.mp i)).trans_eq us) _
      _ = _ := by rw [sum_const_nat (fun _ _ => rfl),card_powerset,us,Nat.mul_comm]
  have l := Nat.mul_le_mul (show 2*nu G+2 ≤ 2*(2*c)+2 by omega)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*nu G ≤ 2*(2*c) by omega))
  unfold kernelSize
  omega

def budgetTest (G : Edges V) (X : Finset V) (c b : ℕ) :=
  if nu G < 2*c-1 then
    ∃ K, Capped G X K (nu G) ∧ K.card ≤ kernelSize (2*c) ∧
      ∃ M, Local (trim G X K) (nu G-c) M ∧ M.card ≤ b
  else
    nu G ≤ b ∨ (nu G-1 ≤ b ∧
      ∃ K, Capped G X K (c-1) ∧ K.card-2*nu G ≤ deficitLimit (c-1) ∧
        BoundedSearch (trim G X K) K (deficitLimit (c-1)) (c-1))

theorem decideBudget (g : Simple G) (v : verts G ⊆ X) (cp : 1 ≤ c) (b : ℕ) :
    beta G (nu G-c) ≤ b ↔ budgetTest G X c b := by
  unfold budgetTest
  split
  next small =>
    constructor
    · intro t
      obtain ⟨K,p⟩ := capExists G X (nu G)
      obtain ⟨M,m,q⟩ := attain (trim G X K) (nu G-c)
      exact ⟨K,p,smallCap g v small p,M,m,q.le.trans ((capBeta g p _).le.trans t)⟩
    rintro ⟨K,p,_,M,m,q⟩
    rw [← capBeta g p]
    exact (betaLe m).trans q
  next big =>
    have n : c ≤ nu G := by omega
    rw [budgetIff cp (by omega),← dropIff cp n]
    refine or_congr Iff.rfl (and_congr Iff.rfl ⟨?_,?_⟩)
    · intro a
      obtain ⟨K,p⟩ := capExists G X (c-1)
      exact ⟨K,p,(cappedSearch g v cp n p).mp a⟩
    rintro ⟨K,p,a⟩
    exact (cappedSearch g v cp n p).mpr a

def dropTest (G : Edges V) (X : Finset V) (c : ℕ) :=
  0 < nu G ∧ budgetTest G X c (nu G-1)

theorem betaViaBoundedGeneral (g : Simple G) (v : verts G ⊆ X) (cp : 1 ≤ c) :
    (beta G (nu G-c) < nu G ↔ dropTest G X c) ∧
    (∀ b, beta G (nu G-c) ≤ b ↔ budgetTest G X c b) := by
  refine ⟨?_,decideBudget g v cp⟩
  rw [dropTest,← decideBudget g v cp]
  omega

end C3
