module
public import Certificates

@[expose] public section
noncomputable section
open Classical Finset TopEnd General
namespace C3
variable {V : Type} {G M F A B H L W : Edges V} {X K U S T Z e f : Finset V} {x y z a b : V} {h k n c : ℕ}

def Witness (G M : Edges V) (h : ℕ) :=
  Match G M ∧ M.card + 1 = nu G ∧ best G (nu G) M ≤ h

def Score (G : Edges V) (X : Finset V) (M : Edges V) (h : ℕ) :=
  ∀ F, PM G X F → (F ∩ M).card ≤ h

theorem dropIff (cp : 1 ≤ c) (cn : c ≤ nu G) :
    beta G (nu G - c) < nu G ↔ ∃ M, Witness G M (c-1) := by
  rw [strictDrop,Riff]
  exact exists_congr fun _ => and_congr_right fun m =>
    and_congr_right fun s => test m s cp cn

theorem radiusIff (cp : 1 ≤ c) (cn : c ≤ nu G) :
    nu G - c + 1 ≤ R G ↔ ∃ M, Witness G M (c-1) := by
  rw [← dropIff cp cn,strictDrop]
  exact Iff.rfl

theorem dichotomy (big : 2*c-1 ≤ nu G) :
    beta G (nu G-c) = nu G-1 ∨ beta G (nu G-c) = nu G := by
  obtain ⟨M,m,s⟩ := attain G (nu G-c)
  have := forcedSize m big
  have := m.1.le
  omega

theorem budgetIff (cp : 1 ≤ c) (big : 2*c-1 ≤ nu G) (q : ℕ) :
    beta G (nu G-c) ≤ q ↔ nu G ≤ q ∨
      (nu G-1 ≤ q ∧ ∃ M, Witness G M (c-1)) := by
  rw [← dropIff cp (by omega)]
  have := dichotomy big
  omega

theorem capInside (v : verts G ⊆ X) (K : Finset V) : verts (trim G X K) ⊆ K := by
  intro t i
  obtain ⟨e,p,q⟩ := memV.mp i
  obtain ⟨r,d⟩ := mem_filter.mp p
  exact by_contra fun n => disjoint_left.mp d q (mem_sdiff.mpr ⟨v (memV.mpr ⟨_,r,q⟩),n⟩)

theorem capLocal (s : Simple G) (p : Capped G X K h) (r l : ℕ) :
    (∃ M, Local G r M ∧ M.card = l) ↔
      ∃ M, Local (trim G X K) r M ∧ M.card = l := by
  have eq := capNu s p
  constructor
  · rintro ⟨A,u,rfl⟩
    obtain ⟨B,m,size,cost⟩ := (capSpectrum s p A.card (ell G A)).mp ⟨A,u.1,rfl,rfl⟩
    refine ⟨B,?_,size⟩
    by_cases lt : B.card < nu (trim G X K)
    · rw [localIff m lt,cost]
      exact (localIff u.1 (by omega)).mp u
    exact MaxM.localAt ⟨m,le_antisymm m.le (by omega)⟩ r
  rintro ⟨A,u,rfl⟩
  obtain ⟨B,m,size,cost⟩ := (capSpectrum s p A.card (ell (trim G X K) A)).mpr ⟨A,u.1,rfl,rfl⟩
  refine ⟨B,?_,size⟩
  by_cases lt : B.card < nu G
  · rw [localIff m lt,cost]
    exact (localIff u.1 (by omega)).mp u
  exact MaxM.localAt ⟨m,le_antisymm m.le (by omega)⟩ r

theorem capBeta (s : Simple G) (p : Capped G X K h) (r : ℕ) :
    beta (trim G X K) r = beta G r := by
  obtain ⟨_,u,e⟩ := (capLocal s p r _).mp (attain G r)
  obtain ⟨_,v,f⟩ := (capLocal s p r _).mpr (attain (trim G X K) r)
  exact le_antisymm ((betaLe u).trans_eq e) ((betaLe v).trans_eq f)

def kernelSize (n : ℕ) := 2*n+(2*n+2)*2^(2*n)

theorem smallKernel (s : Simple G) (v : verts G ⊆ X) (small : nu G < 2*c-1) :
    ∃ K ⊆ X, K.card ≤ kernelSize (2*c) ∧ verts (trim G X K) ⊆ K ∧
      nu (trim G X K) = nu G ∧ ∀ r, beta (trim G X K) r = beta G r := by
  obtain ⟨K,p⟩ := capExists G X (nu G)
  have insideK := capInside v K
  have eq := capNu s p
  refine ⟨_,p.1,?_,insideK,eq,capBeta s p⟩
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

theorem cappedBound (v : verts G ⊆ X) (p : Capped G X K h)
    (w : Witness (trim G X K) M h) :
    K.card - 2*nu (trim G X K) ≤ (2*h+4)*2^(2*h+2) :=
  deficiency (capInside v K) w.1 w.2.1 w.2.2 (survivingCap p v)

theorem cappedDrop (s : Simple G) (v : verts G ⊆ X) (cp : 1 ≤ c) (cn : c ≤ nu G)
    (p : Capped G X K (c-1)) :
    beta G (nu G-c) < nu G ↔
      K.card-2*nu G ≤ (2*(c-1)+4)*2^(2*(c-1)+2) ∧ ∃ M, Witness (trim G X K) M (c-1) := by
  have n := capNu s p
  rw [← capBeta s p,← n,dropIff cp (by omega)]
  exact ⟨fun u => by obtain ⟨M,w⟩ := u; exact ⟨cappedBound v p w,M,w⟩,And.right⟩

end C3
