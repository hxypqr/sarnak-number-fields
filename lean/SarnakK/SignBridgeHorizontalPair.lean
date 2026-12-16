module

public import SarnakK.SignBridgeGrid
public import SarnakK.SignBridgeHorizontalDescent

/-!
# Two independent labels force the original horizontal relation

All constants are explicit. The error, denominator and degree stay unchanged.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Horizontal
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open MvPolynomial

local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

def Marked (e : Coordinates K) (r : ℕ) (f : V → ℝ) (W : Set V)
    (d : ℕ) (B : ℝ) (q : 𝓞 K) : Prop :=
  Relation r (f ∘ timeMul e q) (timeMul e q ⁻¹' W) d B

theorem double_box (e : Coordinates K) (p q : 𝓞 K) {x y : V} {H R : ℝ}
    (hfit : ‖timeMul e p‖ * (‖timeMul e q‖ * R) ≤ H) (hxy : ‖x-y‖ ≤ R) :
    timeMul e (p*q) x ∈ Metric.closedBall (timeMul e (p*q) y) H := by
  rw [Metric.mem_closedBall,dist_eq_norm,← map_sub,timeMul_mul]
  refine ((timeMul e p).le_opNorm _).trans (le_trans ?_ hfit)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact ((timeMul e q).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hxy (norm_nonneg _))

set_option maxHeartbeats 800000 in
theorem relation_of_pair (e : Coordinates K) {p q : 𝓞 K}
    (hp : Prime (Ideal.span {p})) (hq : Prime (Ideal.span {q}))
    (hneq : rationalBelow p ≠ rationalBelow q)
    {f : V → ℝ} {W : Set V} {r d : ℕ} {B H : ℝ} {z : V}
    (hB : 0 ≤ B) (hW : Metric.closedBall z H ⊆ W)
    (hfit : ‖timeMul e p‖ * (‖timeMul e q‖ * radius r B) ≤ H)
    (h₁ : Marked e r f W d B p) (h₂ : Marked e r f W d B q) :
    Relation r f W d B := by
  have hp' : p ≠ 0 := fun h => hp.ne_zero (Ideal.span_singleton_eq_bot.mpr h)
  have hq' : q ≠ 0 := fun h => hq.ne_zero (Ideal.span_singleton_eq_bot.mpr h)
  obtain ⟨P,dP,hP⟩ := h₁
  obtain ⟨Q,dQ,hQ⟩ := h₂
  have hdeg := (totalDegree_sub (pull e q P) (pull e p Q)).trans
    (max_le ((pull_degree _ _ _).trans dP) ((pull_degree _ _ _).trans dQ))
  obtain ⟨y,hy⟩ := (timeMulEquiv e (mul_ne_zero hp' hq')).surjective z
  rw [timeMulEquiv_apply] at hy
  obtain ⟨c,hc⟩ := grid_constant_real hB hdeg y (by
    intro x hx
    have hw : timeMul e (p*q) x ∈ W := by
      apply hW
      rw [← hy]
      exact double_box e p q hfit hx
    have h₁' := hP (timeMul e q x) (by rwa [Set.mem_preimage,← timeMul_mul])
    have h₂' := hQ (timeMul e p x) (by rwa [Set.mem_preimage,← timeMul_mul,mul_comm q p])
    rw [Function.comp_apply,← timeMul_mul] at h₁'
    rw [Function.comp_apply,← timeMul_mul,mul_comm q p] at h₂'
    rw [map_sub,pull_eval,pull_eval]
    rw [abs_le] at h₁' h₂' ⊢
    constructor <;> linarith only [h₁',h₂'])
  obtain ⟨R,dR,hR⟩ := pull_descent_prime e hp hq hneq hc
  refine ⟨R,dR.trans dP,?_⟩
  intro x hx
  obtain ⟨t,ht⟩ := (timeMulEquiv e hp').surjective x
  rw [timeMulEquiv_apply] at ht
  rw [← ht,← pull_eval,hR]
  exact hP t (show timeMul e p t ∈ W by rwa [ht])

end SarnakK.Horizontal
