module

public import SarnakK.RowSignStage

/-!
# Recovering the spatial constraint from the common comparison weight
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

open TwoStep
open ColourMatrix (column)
variable {r d : ℕ}
local notation "U" => (Fin r → ℝ)
local notation "Zr" => (Fin r → ℤ)
local notation "PathV" => ((Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ)

variable {e : Coordinates K}

variable {A : Stage e r} {x y z a b c p q : 𝓞 K} {T : ℝ} {k : ℕ}
    {E F : (Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ}
    {u v : Fin r → ℤ} {D P : MvPolynomial (Fin (Module.finrank ℚ K)) ℤ}

theorem Link.location (H : Link A x a y b E u D T k) (ha : a ≠ 0) :
    ‖timeMul e b (rawTime e x) - timeMul e a (rawTime e y)‖ ≤
      ‖timeMul e a‖ * (T*A.h) := by
  obtain ⟨t,ht⟩ := (timeMulEquiv e ha).surjective (rawTime e x)
  rw [timeMulEquiv_apply] at ht
  have h₁ : A.weight x a t = 1 := by simp [Stage.weight,ht]
  have h₂ := H.control.forward t
  rw [h₁,mul_one,Stage.weight] at h₂
  have h₃ : ‖timeMul e b t - rawTime e y‖ ≤ T*A.h :=
    (div_le_iff₀ A.pos).mp (le_trans (le_add_of_nonneg_left zero_le_one) h₂)
  have h₄ := ((timeMul e a).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _))
  rw [map_sub,← timeMul_mul,mul_comm a b,timeMul_mul,ht] at h₄
  exact h₄

theorem Related.location (H : Related A x p y q T k) (hq : q ≠ 0)
    {C Q : ℝ} (hm : ‖timeMul e q‖ ≤ C*Q) :
    ‖timeMul e p (rawTime e x) - timeMul e q (rawTime e y)‖ ≤
      (C*T)*Q*A.h := by
  obtain ⟨E,u,D,h⟩ := H
  refine (h.location hq).trans ?_
  rw [show C*T*Q*A.h = C*Q*(T*A.h) by ring]
  exact mul_le_mul_of_nonneg_right hm
    (mul_nonneg (zero_le_one.trans h.control.one) A.pos.le)

theorem Stage.weight_transfer (A : Stage e r) (x a y b : 𝓞 K)
    {Q C H : ℝ} (hq : 0 < Q) (hc : 1 ≤ C) (hh : 1 ≤ H)
    (ha : ∀ t : V, Q * ‖t‖ ≤ C * ‖timeMul e a t‖)
    (hb : ‖timeMul e b‖ ≤ C * Q)
    (hxy : ‖timeMul e b (rawTime e x) - timeMul e a (rawTime e y)‖ ≤ H*Q*A.h) (t : V) :
    A.weight y b t ≤ (1 + C*(C+H)) * A.weight x a t := by
  let u := ‖timeMul e a t - rawTime e x‖
  have hu : 0 ≤ u := norm_nonneg _
  have hm : Q * ‖timeMul e b t - rawTime e y‖ ≤ C * (C*Q*u + H*Q*A.h) := by
    refine (ha _).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hc))
    rw [map_sub,← timeMul_mul,mul_comm a b,timeMul_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (timeMul e b (rawTime e x)) _).trans
      (add_le_add ?_ hxy)
    rw [← map_sub]
    exact ((timeMul e b).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb hu)
  have hs := A.pos
  have h' : ‖timeMul e b t - rawTime e y‖ ≤ C * (C*u + H*A.h) := by
    apply le_of_mul_le_mul_left _ hq
    exact hm.trans_eq (by ring)
  change 1 + ‖timeMul e b t - rawTime e y‖ / A.h ≤ (1+C*(C+H)) * (1+u/A.h)
  refine (add_le_add_right (div_le_div_of_nonneg_right h' hs.le) _).trans ?_
  field_simp
  nlinarith [show 0 ≤ C^2 * A.h by positivity,show 0 ≤ C*H*u by positivity]

end SarnakK.SimLift
