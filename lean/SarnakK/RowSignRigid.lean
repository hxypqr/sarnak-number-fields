module

public import SarnakK.RowSignStage

/-!
# Two disjoint prime colours remove a common intermediate label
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

def Stage.window (A : Stage e r) (x a : 𝓞 K) : Set V :=
  {t | ‖timeMul e a t - rawTime e x‖ ≤ A.h}

def Stage.price (A : Stage e r) (T : ℝ) (k : ℕ) : ℝ :=
  2 * (T * 2^k) + A.law.scale * (T * 2^k)^2

def Stage.Room (A : Stage e r) (a : 𝓞 K) (T : ℝ) (k : ℕ) : Prop :=
  ‖timeMul e a‖ * gridWidth A.d (A.price T k) ≤ A.h

theorem Stage.window_nonempty (A : Stage e r) (x : 𝓞 K) (ha : a ≠ 0) :
    (A.window x a).Nonempty := by
  obtain ⟨t,ht⟩ := (timeMulEquiv e ha).surjective (rawTime e x)
  rw [timeMulEquiv_apply] at ht
  refine ⟨t,?_⟩
  change ‖timeMul e a t - rawTime e x‖ ≤ A.h
  rw [ht,sub_self,norm_zero]
  exact A.pos.le

theorem Link.small (H : Link A x a y b E u D T k) :
    Small (A.window x a) (T*2^k) E := by
  intro t ht
  have h : A.weight x a t ≤ 2 :=
    (add_le_add_right ((div_le_one A.pos).mpr ht) (1:ℝ)).trans_eq (by norm_num)
  have ht' : ‖E t‖ ≤ T*2^k :=
    (H.control.left t).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (A.weight_one x a t)) h _)
      (zero_le_one.trans H.control.one))
  rwa [Prod.norm_def,max_le_iff,Real.norm_eq_abs] at ht'

theorem Link.delta (H : Link A x a y b E u D T k) (H' : Link A x a y b F v P T k)
    (ha : a ≠ 0) : ‖column u - column v‖ ≤ 2*(T*2^k) :=
  shift_difference A.law.alt H.compare.eqn H'.compare.eqn (A.window_nonempty x ha)
    H.small H'.small

set_option synthInstance.maxHeartbeats 140000 in
theorem Link.rigid (H : Link A x a y b E u D T k) (H' : Link A x a y b F v P T k)
    (ha : a ≠ 0) (hR : A.Room a T k)
    (hz : form A.law.B (column u - column v) = 0) :
    ∃ n : ℤ, D-P = C n := by
  have ht := H.control.one
  have h := centre_difference_bound A.law.alt H.compare.eqn H'.compare.eqn
    H.small H'.small (by positivity) A.law.pos A.law.bound hz
  refine window_constant e ha (H.compare.level.sub H'.compare.level).degree
    (rawTime e x) hR ?_
  intro t hh
  rw [intEval,map_sub]
  exact h t hh

theorem Link.descend_pair
    (H : Link A x (a*p) y (b*p) E u D T k)
    (H' : Link A x (a*q) y (b*q) F u P T k)
    (hp : Prime (Ideal.span {p})) (hq : Prime (Ideal.span {q}))
    (hne : rationalBelow p ≠ rationalBelow q) (ha : a ≠ 0)
    (hR : A.Room (a*p*q) T k) :
    ∃ E' D', Link A x a y b E' u D' T k := by
  have hp' : p ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr hp.ne_zero
  have hq' : q ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr hq.ne_zero
  have h₁ := H.substitute q
  have h₂ := H'.substitute p
  rw [mul_right_comm a q p,mul_right_comm b q p] at h₂
  have hz : form A.law.B (column u - column u) = 0 := by
    ext
    simp [form]
  obtain ⟨n,hn⟩ := h₁.rigid h₂ (mul_ne_zero (mul_ne_zero ha hp') hq') hR hz
  obtain ⟨W,hU,hU'⟩ := H.compare.level.descend H'.compare.level A.nonzero hp hq hne hn
  rw [← hU'] at H
  exact ⟨_,W,H.descend hp' hU⟩

end SarnakK.SimLift
