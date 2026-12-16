module

public import SarnakK.DetectKHigher
public import SarnakK.DetectKWeylSplit
public import SarnakK.DetectKCross

/-! # Additivity of the logarithm on commuting pairs -/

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


open Polynomial PowerPath

variable {x y : X.G}

theorem power_one (i : X.I) : A.powerPoly 1 i = 0 := by
  apply on_naturals
  intro n
  rw [← A.flow_coord,A.flow_nat,one_pow,A.law.zero,Pi.zero_apply,eval_zero]

theorem power_zero (x : X.G) (i : X.I) : (A.powerPoly x i).eval 0 = 0 := by
  rw [← A.flow_coord,A.flow_zero,A.law.zero,Pi.zero_apply]

theorem power_commute (h : Commute x y) (i : X.I) (p : MvPolynomial (X.I ⊕ X.I) ℚ)
    (hp : ∀ a b, X.coord (a*b) i = p.eval₂ (algebraMap ℚ ℝ) (Sum.elim (X.coord a) (X.coord b))) :
    A.powerPoly (x*y) i =
      specialize (algebraMap ℚ ℝ) p (Sum.elim (A.powerPoly x) (A.powerPoly y)) := by
  apply on_naturals
  intro n
  rw [← A.flow_coord,A.flow_nat,h.mul_pow,hp,eval_specialize]
  congr 1
  funext j
  cases j <;> simp only [Sum.elim_inl,Sum.elim_inr,← A.flow_coord,A.flow_nat]

include A in
theorem log_commute (h : Commute x y) :
    X.lieCoord s (x*y) = X.lieCoord s x + X.lieCoord s y := by
  funext i
  obtain ⟨p,_,hp⟩ := (A.law.formula i).2
  let f := algebraMap ℚ ℝ
  have hh {u v : X.G} (hc : Commute u v) :
      (A.powerPoly (u*v) i).coeff 1 =
      (∑ j, f (p.coeff (Finsupp.single (Sum.inl j) 1)) * (A.powerPoly u j).coeff 1) +
      (∑ j, f (p.coeff (Finsupp.single (Sum.inr j) 1)) * (A.powerPoly v j).coeff 1) := by
    rw [A.power_commute hc i p hp,first_coeff,Fintype.sum_sum_type]
    · rfl
    intro j
    cases j with
    | inl j => exact A.power_zero _ _
    | inr j => exact A.power_zero _ _
  have hu := hh (Commute.one_right x)
  have hv := hh (Commute.one_left y)
  simp only [mul_one,one_mul,A.power_one,Polynomial.coeff_zero,mul_zero,Finset.sum_const_zero,
    add_zero,zero_add] at hu hv
  rw [Pi.add_apply,A.log_flow,A.log_flow,A.log_flow,hu,hv]
  exact hh h

theorem first_commute (h : Commute x y) :
    A.firstKind (x*y) = A.firstKind x + A.firstKind y := by
  apply A.firstEquiv.injective
  change X.columns s _ = X.columns s _
  rw [map_add,A.columns_first,A.columns_first,A.columns_first,A.log_commute h]

theorem first_zero : A.firstKind 1 = 0 := by
  have h := A.first_commute (Commute.one_left (1 : X.G))
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem first_inv (x : X.G) : A.firstKind x⁻¹ = -A.firstKind x := by
  have h := A.first_commute (Commute.inv_right (Commute.refl x))
  rw [mul_inv_cancel,A.first_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
