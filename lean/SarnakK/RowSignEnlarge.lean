module

public import SarnakK.RowSignPolyPair
public import SarnakK.RaisingBridgeEnlarge

/-!
# Enlarging a local polynomial comparison to its global weighted norm
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

open Overlap
open ColourMatrix (column applyReal IntegralOver)
variable {I P S : Finset (𝓞 K)} {G : Arcs I P} {t D U : ℝ}
    {e : Coordinates K} {d r n : ℕ}

variable {A : Stage e r} {W : EdgeBook e r I P}
    {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}
    {T E : ℝ} {k : ℕ}


theorem Stage.weight_ball {Q C : ℝ} (b : Band e P Q C) (A : Stage e r)
    (x a : 𝓞 K) (ha : a ∈ P) :
    ∃ y : V, ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall y ρ ⊆ A.window x a ∧
      ∀ t, t ∈ Metric.closedBall y (C^2*A.weight x a t*ρ) := by
  obtain ⟨y,hy⟩ := (timeMulEquiv e (b.ne ha)).surjective (rawTime e x)
  rw [timeMulEquiv_apply] at hy
  have hq := b.positive
  have hc := b.one
  have hh := A.pos
  have hc' : 0 < C := zero_lt_one.trans_le hc
  refine ⟨y,A.h/(C*Q),by positivity,?_,?_⟩
  · intro t ht
    rw [Metric.mem_closedBall,dist_eq_norm,le_div_iff₀ (by positivity : 0 < C*Q),mul_comm] at ht
    change ‖timeMul e a t - rawTime e x‖ ≤ A.h
    rw [← hy,← map_sub]
    exact ((timeMul e a).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (b.expand a ha) (norm_nonneg _)).trans ht)
  intro t
  rw [Metric.mem_closedBall,dist_eq_norm]
  have hl := b.lower a ha (t-y)
  rw [map_sub,hy] at hl
  calc
    ‖t-y‖ ≤ C*‖timeMul e a t - rawTime e x‖/Q := (le_div_iff₀ hq).mpr (by rwa [mul_comm])
    _ = C^2*(‖timeMul e a t - rawTime e x‖/A.h)*(A.h/(C*Q)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))
      (by positivity)

theorem enlarge_poly (e : Coordinates K) (k : ℕ) :
    ∃ F : ℝ, 0 < F ∧ ∀ {r : ℕ} {A : Stage e r} {P : Finset (𝓞 K)}
      {Q C : ℝ}, Band e P Q C → ∀ (x a : 𝓞 K), a ∈ P →
      ∀ {T : ℝ}, 0 ≤ T → ∀ {f : V → ℝ}, PolyFn k f →
      (∀ t ∈ A.window x a, |f t| ≤ T) →
      ∀ t, |f t| ≤ F*T*(C^2)^k * (A.weight x a t)^k := by
  obtain ⟨F,hF,h⟩ := Horizontal.polynomial_enlarge J k
  refine ⟨F,hF,?_⟩
  intro r A P Q C b x a ha T hT f hf hs t
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨y,ρ,hρ,hy,ht⟩ := Stage.weight_ball b A x a ha
  rw [he,mul_assoc,← mul_pow]
  apply h p hp y ρ T hρ hT _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ b.one)
    (A.weight_one _ _ _)) t (ht t)
  intro u hu
  rw [← he]
  exact hs _ (hy hu)

end SarnakK.SimLift
