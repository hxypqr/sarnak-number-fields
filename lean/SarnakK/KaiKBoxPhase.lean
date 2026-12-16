module

public import SarnakK.KaiKBoxWeyl
public import SarnakK.KaiKBoxPull

/-!
# Factoring the two circle observables on a common cube
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical
open NumberField OrdinaryLaw PrimeTransfer Filter MvPolynomial Horizontal

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "G" => 𝓞 K

local notation "J" => Fin dK
local notation "V" => (Fin dK → ℝ)

open Malcev MarkWave ArchPeriod

def edgePoly (e : Coordinates K) (p q : G) (U W : MvPolynomial J ℝ) :=
  timePull e p U - timePull e q W

theorem edgePoly_degree (e : Coordinates K) (p q : G) (o : ℤ)
    {U W : MvPolynomial J ℝ} {s : ℕ} (hU : U.totalDegree ≤ s) (hW : W.totalDegree ≤ s) :
    (edgePoly e p q (C (o:ℝ)*U) (C (o:ℝ)*W)).totalDegree ≤ s := by
  refine (totalDegree_sub _ _).trans (max_le
    ((timePull_degree _ _ _).trans ((totalDegree_mul _ _).trans ?_))
    ((timePull_degree _ _ _).trans ((totalDegree_mul _ _).trans ?_)))
  · rwa [totalDegree_C,zero_add]
  · rwa [totalDegree_C,zero_add]

theorem edgePoly_eval (e : Coordinates K) (p q : G) (U W : MvPolynomial J ℝ) (x : V) :
    eval x (edgePoly e p q U W) =
      eval (timeMul e p x) U - eval (timeMul e q x) W := by
  rw [edgePoly,map_sub,timePull_eval,timePull_eval]

private theorem circle_pair (u v : ℝ) (a b : ℂ) :
    (a * (Circle.exp (2*Real.pi*u):ℂ)) * conj (b * (Circle.exp (2*Real.pi*v):ℂ)) =
      (a*conj b) * (Circle.exp (2*Real.pi*(u-v)):ℂ) := by
  rw [mul_sub, Circle.exp_sub, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
    map_mul (starRingEnd ℂ)]
  ring

/-- The phase difference keeps the lower bound because the constants
factored out of the two scalar observables are at most one in norm. -/
theorem edgePoly_mean (e : Coordinates K) (p q m : G) (d l : ℕ)
    {P : Presentation} {M : Realization P} {s D : ℕ} (hM : NilSize M s D) (hd : P.dim = 1)
    {F H : Space P.dim → ℂ} (hF : P.chart.Observable P.L F) (hH : P.chart.Observable P.L H)
    {w : Fin P.dim} {o : ℤ} (hw : NilPair.Character M w o F) (hw' : NilPair.Character M w o H)
    (g k : Fin P.dim → MvPolynomial J ℝ) :
    ‖𝔼 t : ↥(cube e l), F (coords g (rawTime e (p*(m+d*t.val)))) *
      conj (H (coords k (rawTime e (q*(m+d*t.val)))))‖ ≤
    ‖𝔼 t : ↥(cube e l), (Circle.exp (2*Real.pi*
      eval (rawTime e (m+d*t.val)) (edgePoly e p q (C (o:ℝ)*g w) (C (o:ℝ)*k w))):ℂ)‖ := by
  have h (n : G) :
      F (coords g (rawTime e (p*n))) * conj (H (coords k (rawTime e (q*n)))) =
      (F 0 * conj (H 0)) * (Circle.exp (2*Real.pi*
        eval (rawTime e n) (edgePoly e p q (C (o:ℝ)*g w) (C (o:ℝ)*k w))):ℂ) := by
    rw [circle_scalar hM hd hw, circle_scalar hM hd hw', circle_pair,
      edgePoly_eval, timeMul_raw, timeMul_raw,
      map_mul (eval _), map_mul (eval _), eval_C, eval_C]
    rfl
  have hc : ‖F 0 * conj (H 0)‖ ≤ 1 := by
    rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hF.unit _)).trans (hH.unit _)
  simp only [h, ← Finset.mul_expect]
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hc

end SarnakK.PrimeTransfer.MarkGraph
