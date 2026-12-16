module

public import SarnakK.DetectKCorrections

/-! # Abelian factorization for every filtration degree -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic
open MeasureTheory AddCircle Vertical
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L B P r : ℕ} (A : X.CentralData s M)
local notation "dK" => Module.finrank ℚ K
local notation "𝕋" => AddCircle (1:ℝ)



variable {g : 𝓞 K → X.G} {F : X.G ⧸ X.lattice → ℂ} {m : ℤ} {hg : X.ExactGrid}

theorem commuting_factors (hc : ∀ x y : X.G, Commute x y)
    (h : AdaptedSignal A hg L P g F m) (hL : 0 < L)
    {k : X.I → ℤ} (hj : k A.j ≠ 0) (hk : ∀ i, (k i).natAbs ≤ B)
    {i : X.I} (hi : k i ≠ 0)
    (hu : (Terms.monomials e (X.degree i)).Spans (fun t => form k (A.firstKind (g t))))
    (hs : Weyl.Split e (X.degree i) L B (fun t => form k (A.firstKind (g t)))) :
    adaptedFactors A hg L (2*(B*B)) g := by
  obtain ⟨q,hq,hq',R,hR,hz,hr,hs⟩ := hs
  let S := (fun t => form k (A.firstKind (g t)))-R
  have hS : (Terms.monomials e (X.degree i)).Spans S := minus_spans hu hR
  let ε := fun t => A.ray i (S t/k i)
  let γ := fun t => A.ray i (R t/k i)
  let f := fun t => (ε t)⁻¹ * g t * (γ t)⁻¹
  have hε : A.GroupPolynomial ε := A.divided_path hS hc _
  have hγ : A.GroupPolynomial γ := A.divided_path hR hc _
  have hf : A.GroupPolynomial f := by
    apply (A.group_polynomial_iff _).mpr
    exact X.paths.mul_mem (X.paths.mul_mem (X.paths.inv_mem ((A.group_polynomial_iff _).mp hε))
      ((A.group_polynomial_iff _).mp h.polynomial)) (X.paths.inv_mem ((A.group_polynomial_iff _).mp hγ))
  have h₁ : ε 0 = 1 := by simp [ε,S,h.initial,A.first_zero,hz,A.ray_zero]
  have h₂ : γ 0 = 1 := by simp [γ,hz,A.ray_zero]
  have hB := hq.trans_le hq'
  have hB' : B*B ≤ 2*(B*B) := by omega
  refine ⟨A.kernel hc k,A.kernel_axis hc hj,A.kernel_height hc hj hB hk,ε,f,γ,hε,hf,hγ,
    h₁,?_,h₂,A.divided_smooth hc hg hL i (hs.mono ?_) hi,
    A.divided_rational hc hg i hr hq hi ((Nat.mul_le_mul hq' (hk _)).trans hB'),?_,?_⟩
  · simp [f,h.initial,h₁,h₂]
  · exact Nat.cast_le.mpr ((Nat.le_mul_of_pos_right _ hB).trans hB')
  · intro t
    exact A.kernel_correction hc hi (sub_add_cancel _ _).symm
  intro t
  simp only [f,← mul_assoc,mul_inv_cancel,inv_mul_cancel_right,one_mul]

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData

namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace

open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L B W : ℕ} {A : X.CentralData s M}
    {hg : X.ExactGrid} {g : 𝓞 K → X.G}

theorem adaptedFactors.mono (h : adaptedFactors A hg L B g) (hb : B ≤ W) :
    adaptedFactors A hg L W g := by
  obtain ⟨H,h₁,h₂,ε,f,γ,hε,hf,hγ,e₀,f₀,g₀,hs,⟨q,hq,hq',hr⟩,hh,he⟩ := h
  exact ⟨H,h₁,h₂.mono hb,ε,f,γ,hε,hf,hγ,e₀,f₀,g₀,fun t ht j =>
    (hs t ht j).trans (by gcongr),⟨q,hq,hq'.trans hb,hr⟩,hh,he⟩

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
