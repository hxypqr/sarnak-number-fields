module

public import SarnakK.RaisingBridgeCommonFamily
public import SarnakK.RaisingBridgeRealPath
public import SarnakK.RaisingBridgeRescale

/-!
# Normalized horizontal characters and their kernels

A line is parametrized so the horizontal coordinate on it is the
identity and integer parameters give lattice points. The kernel chart
uses one fewer coordinate and an extension of the projection polynomial
away from the kernel.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open OrdinaryLaw Horizontal MvPolynomial

variable {p : Presentation} {M : Realization p} {s D r A E : ℕ}

structure NormalLine (M : Realization p) (s D : ℕ) where
  χ : M.G → ℝ
  add : ∀ x y, χ (x*y) = χ x + χ y
  form : MvPolynomial (Fin p.dim) ℝ
  degree : form.totalDegree ≤ s
  character : ∀ x, χ x = eval (M.law.coord x) form
  u : ℝ → M.G
  flow : ∀ x y, u (x+y) = u x * u y
  right : ∀ x, χ (u x) = x
  integral : ∀ n : ℤ, u n ∈ M.lattice
  poly : Fin p.dim → MvPolynomial Unit ℝ
  power : ∀ j, (poly j).totalDegree ≤ s
  path : ∀ x j, M.law.coord (u x) j = eval (fun _ => x) (poly j)
  lip : ∀ x : ℝ, |x| ≤ 1 → p.L * ‖M.law.coord (u x)‖ ≤ D * |x|

structure KernelModel (U : NormalLine M s D) (r A E : ℕ) where
  base : Presentation
  N : Realization base
  dim : base.dim ≤ r
  size : NilSize N A E
  lift : N.G →* M.G
  lattice : ∀ γ ∈ N.lattice, lift γ ∈ M.lattice
  project : M.G → N.G
  recover : ∀ x, U.χ x = 0 → lift (project x) = x
  poly : Fin base.dim → MvPolynomial (Fin p.dim) ℝ
  degree : ∀ j, (poly j).totalDegree ≤ A
  path : ∀ x j, N.law.coord (project x) j = eval (M.law.coord x) (poly j)
  distortion : ∀ t : ℝ, |t| ≤ (D:ℝ)+1 → ∀ x : N.G,
    min 2 (p.L * ‖M.law.coord (U.u t * lift x * (U.u t)⁻¹)‖) ≤ base.L * ‖N.law.coord x‖

namespace NormalLine

variable (U : NormalLine M s D)

theorem flow_zero : U.u 0 = 1 := by
  have h := U.flow 0 0
  rw [zero_add] at h
  exact (mul_left_cancel (show U.u 0 * U.u 0 = U.u 0 * 1 by rw [← h,mul_one]))

theorem flow_sub (t v : ℝ) : U.u (t-v) = U.u t * (U.u v)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq,← U.flow,sub_add_cancel]

theorem neg (x : M.G) : U.χ (x⁻¹) = -U.χ x := by
  have h := U.add x⁻¹ x
  rw [inv_mul_cancel,← U.flow_zero,U.right] at h
  linarith

theorem between {x : M.G} {a b : ℝ} (h : U.χ x = a+b) :
    U.χ ((U.u a)⁻¹ * x * (U.u b)⁻¹) = 0 := by
  rw [U.add,U.add,U.neg,U.neg,U.right,U.right,h]
  ring

theorem eval_degree {t : ℕ} {g : Fin p.dim → MvPolynomial (Fin t) ℝ}
    (hg : ∀ i, (g i).totalDegree ≤ s) :
    (bind₁ g U.form).totalDegree ≤ s*s :=
  (substitution_degree _ hg U.form).trans (Nat.mul_le_mul_right _ U.degree)

theorem eval_at {t : ℕ} (g : Fin p.dim → MvPolynomial (Fin t) ℝ) (x : Fin t → ℝ) :
    eval x (bind₁ g U.form) = U.χ (M.law.coord.symm (coords g x)) := by
  rw [substitution_eval,U.character,Equiv.apply_symm_apply]
  rfl

end NormalLine

namespace KernelModel

variable {U : NormalLine M s D} (V : KernelModel U r A E)

def frozen (F : Space p.dim → ℂ) (t : ℝ) (x : Space V.base.dim) :=
  F (M.law.coord (U.u t * V.lift (V.N.law.coord.symm x)))

theorem frozen_obs (hM : NilSize M s D) {F : Space p.dim → ℂ} (hF : p.chart.Observable p.L F)
    {t : ℝ} (ht : |t| ≤ (D:ℝ)+1) : V.base.chart.Observable V.base.L (V.frozen F t) := by
  refine ⟨fun x => hF.unit _,?_,?_⟩
  · intro i x m
    let a := V.N.law.coord.symm x
    have hx := V.N.law.coord.apply_symm_apply x
    change V.N.law.coord a = x at hx
    have he := V.size.exactAction.power a i m
    rw [hx] at he
    rw [frozen,frozen,← he,Equiv.symm_apply_apply,map_mul V.lift,← mul_assoc]
    exact M.invariant hF (V.lattice _ (V.N.axis i m)) _
  intro x y
  obtain ⟨a,rfl⟩ := V.N.law.coord.surjective x
  obtain ⟨b,rfl⟩ := V.N.law.coord.surjective y
  simp only [frozen,Equiv.symm_apply_apply,V.size.displacement]
  refine le_trans (le_min ?_ ?_) (V.distortion t ht (a*b⁻¹))
  · exact (norm_sub_le _ _).trans ((add_le_add (hF.unit _) (hF.unit _)).trans_eq (by norm_num))
  refine (hF.lip _ _).trans_eq ?_
  rw [hM.displacement,map_mul V.lift,map_inv V.lift,mul_inv_rev]
  simp only [mul_assoc]

end KernelModel

end SarnakK.PrimeTransfer
