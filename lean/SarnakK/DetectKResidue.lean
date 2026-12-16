module

public import SarnakK.DetectKProgressionSplit

/-! # Freezing the rational correction on one residue class -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}


variable {q D : ℕ} {x y : X.G}

def periodCost (s : ℕ) := 1+(1+s+1)*s

def latticeCost (s : ℕ) := 1+(1+(1+s)*s+1)*s

theorem integral_of_related (hg : X.ExactGrid) (hz : X.coord 1 = 0)
    (hq : 0 < q) (hx : Related X.coord q q x 1) : x ∈ X.lattice := by
  apply (hg x).mpr
  intro i
  have h := hx i
  rw [hz,Pi.zero_apply] at h
  exact h.integer hq

theorem PeriodicPath.freeze (hp : PeriodicPath X B g) (h : Control A B) (hg : X.ExactGrid) :
    ∃ m : ℕ, 0 < m ∧ m ≤ B^periodCost s ∧ ∀ t u,
      reduceMod K m t = reduceMod K m u → (g t)⁻¹*g u ∈ X.lattice := by
  obtain ⟨q,hq,hq',hh⟩ := hp
  obtain ⟨D,hD,hL⟩ := h.laws
  let m := productCost D s (cost D s q) q
  have hm : 0 < m := productCost_pos hL.pos (cost_pos hL.pos hq) hq
  have ht : cost D s q ≤ B^(1+s) := by
    rw [pow_add,pow_one]
    exact Nat.mul_le_mul hD (Nat.pow_le_pow_left hq' _)
  refine ⟨m,hm,?_,?_⟩
  · rw [periodCost,pow_add,pow_one,pow_mul,pow_succ B (1+s)]
    exact Nat.mul_le_mul hD (Nat.pow_le_pow_left (Nat.mul_le_mul ht hq') _)
  intro t u he
  have h₁ := hL.product (hL.inverse (hh (m := m) (a := t) rfl)) (hh he.symm)
  rw [inv_mul_cancel] at h₁
  exact integral_of_related hg A.law.zero hm h₁

theorem multiples_related (hz : X.coord 1 = 0)
    (hx : ∀ i, IntegerMultiple q (X.coord x i)) : Related X.coord q 1 x 1 := by
  intro i
  obtain ⟨n,hn⟩ := hx i
  rw [hz,Pi.zero_apply]
  exact ⟨q*n,0,by rw [Nat.cast_one,one_mul,hn,Int.cast_mul,Int.cast_natCast],by simp,by simp⟩

theorem PeriodicPath.conjugation (hp : PeriodicPath X B g) (h : Control A B)
    (hg : X.ExactGrid) : ∃ m : ℕ, 0 < m ∧ m ≤ B^latticeCost s ∧
      ∀ t (z : X.G), (∀ i, IntegerMultiple m (X.coord z i)) →
        (g t)⁻¹*z*g t ∈ X.lattice := by
  obtain ⟨q,hq,hq',hh⟩ := hp
  obtain ⟨D,hD,hL⟩ := h.laws
  let p := productCost D s (cost D s q) 1
  let m := productCost D s p q
  have hp : 0 < p := productCost_pos hL.pos (cost_pos hL.pos hq) one_pos
  have hm : 0 < m := productCost_pos hL.pos hp hq
  have ht : cost D s q ≤ B^(1+s) := by
    rw [pow_add,pow_one]
    exact Nat.mul_le_mul hD (Nat.pow_le_pow_left hq' _)
  have ht' : p ≤ B^(1+(1+s)*s) := by
    rw [pow_add,pow_one,pow_mul]
    unfold p productCost
    rw [mul_one]
    exact Nat.mul_le_mul hD (Nat.pow_le_pow_left ht _)
  refine ⟨m,hm,?_,?_⟩
  · rw [latticeCost,pow_add,pow_one,pow_mul,pow_succ B (1+(1+s)*s)]
    exact Nat.mul_le_mul hD (Nat.pow_le_pow_left (Nat.mul_le_mul ht' hq') _)
  intro t z hz
  have hv := hh (m := m) (a := t) rfl
  have h₁ := hL.product (hL.product (hL.inverse hv) (multiples_related A.law.zero hz)) hv
  rw [mul_one,inv_mul_cancel] at h₁
  exact integral_of_related hg A.law.zero hm h₁

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
