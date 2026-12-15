module

public import SarnakK.EdgeComparison

/-!
# Orthogonality for the quotient label constraint

The position at x is paired with p in the Fourier phase but it
is labelled by q in the graph. Twisting the prime amplitudes by
inverse labels therefore tests q aₓ = p aᵧ. The character sum is
unnormalized and contributes the full order of the quotient.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Frequency
open MeasureTheory
open scoped BigOperators Classical ComplexConjugate

variable {G Ω V I : Type} [CommGroup G]

def twist (z : Ω → V → ℂ) (a : V → G) (ψ : AddChar (Additive G) ℂ) :
    Ω → V → ℂ :=
  fun ξ x => z ξ x * ψ (Additive.ofMul (a x))

theorem twist_meas [MeasurableSpace Ω] (z : Ω → V → ℂ) (a : V → G)
    (ψ : AddChar (Additive G) ℂ) (hz : ∀ x, Measurable (fun ξ => z ξ x)) (x : V) :
    Measurable (fun ξ => twist z a ψ ξ x) :=
  (hz x).mul measurable_const

variable [Fintype G]

theorem twist_unit (z : Ω → V → ℂ) (a : V → G) (ψ : AddChar (Additive G) ℂ)
    (hz : ∀ ξ x, ‖z ξ x‖ = 1) (ξ : Ω) (x : V) : ‖twist z a ψ ξ x‖ = 1 := by
  rw [twist, norm_mul, hz, ψ.norm_apply, one_mul]

theorem twist_conj (ψ : AddChar (Additive G) ℂ) (r : Additive G) :
    ψ (-r) = conj (ψ r) := by
  have hr : ψ r ≠ 0 := by
    intro hz
    have hu := ψ.norm_apply r
    rw [hz, norm_zero] at hu
    exact zero_ne_one hu
  have h₀ : ψ 0 = 1 := by
    apply mul_left_cancel₀ hr
    rw [← AddChar.map_add_eq_mul, add_zero, mul_one]
  apply mul_left_cancel₀ hr
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, h₀, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ψ.norm_apply]
  simp

theorem twist_pairPhase (z : Ω → V → ℂ) (χ : Ω → I → ℂ) (a : V → G) (g : I → G)
    (x y : V) (p q : I) (ξ : Ω) :
    (∑ ψ : AddChar (Additive G) ℂ,
      pairPhase (twist z a ψ) (twist χ (fun i => (g i)⁻¹) ψ) x y p q ξ) =
      if g q * a x = g p * a y then
        (Fintype.card G : ℝ) * pairPhase z χ x y p q ξ else 0 := by
  let u := Additive.ofMul (a x) + Additive.ofMul ((g p)⁻¹)
  let v := Additive.ofMul (a y) + Additive.ofMul ((g q)⁻¹)
  have he : u - v = 0 ↔ g q * a x = g p * a y := by
    rw [sub_eq_zero]
    change a x * (g p)⁻¹ = a y * (g q)⁻¹ ↔ _
    have hx : (g q * g p) * (a x * (g p)⁻¹) = g q * a x := by
      rw [mul_mul_mul_comm, mul_inv_cancel, mul_one]
    have hy : (g q * g p) * (a y * (g q)⁻¹) = g p * a y := by
      rw [mul_comm (g q) (g p), mul_mul_mul_comm, mul_inv_cancel, mul_one]
    constructor
    · intro h
      exact hx.symm.trans ((congrArg (fun b => g q * g p * b) h).trans hy)
    · intro h
      exact mul_left_cancel (hx.trans (h.trans hy.symm))
  have hp (ψ : AddChar (Additive G) ℂ) :
      pairPhase (twist z a ψ) (twist χ (fun i => (g i)⁻¹) ψ) x y p q ξ =
        ((z ξ x * χ ξ p * conj (z ξ y * χ ξ q)) * ψ (u - v)).re := by
    rw [pairPhase, sub_eq_add_neg, AddChar.map_add_eq_mul, twist_conj]
    apply congrArg Complex.re
    simp only [twist, u, v, AddChar.map_add_eq_mul, map_mul]
    ring
  have hc : Fintype.card (Additive G) = Fintype.card G :=
    Fintype.card_congr (show Additive G ≃ G from Equiv.refl G)
  simp_rw [hp]
  rw [← Complex.re_sum, ← Finset.mul_sum, AddChar.sum_apply_eq_ite, hc]
  by_cases h : g q * a x = g p * a y
  · rw [ite_eq_left (he.mpr h), ite_eq_left h,
      mul_comm _ (Fintype.card G : ℂ), Complex.mul_re]
    simp [pairPhase]
  · rw [ite_eq_right (mt he.mp h), ite_eq_right h, mul_zero, Complex.zero_re]

variable [MeasurableSpace Ω] {μ : Measure Ω} {A : Finset V}

theorem twist_pairWeight (z : Ω → ↥A → ℂ) (χ : Ω → I → ℂ) (a : ↥A → G) (g : I → G)
    (w : Ω → ℝ) (x y : ↥A) (p q : I)
    (hi : ∀ ψ : AddChar (Additive G) ℂ, Integrable (fun ξ =>
      w ξ * pairPhase (twist z a ψ) (twist χ (fun i => (g i)⁻¹) ψ) x y p q ξ) μ) :
    (∑ ψ : AddChar (Additive G) ℂ,
      pairWeight μ (twist z a ψ) (twist χ (fun i => (g i)⁻¹) ψ) w x y p q) =
      if g q * a x = g p * a y then
        (Fintype.card G : ℝ) * pairWeight μ z χ w x y p q else 0 := by
  unfold pairWeight
  rw [← integral_finsetSum _ (fun ψ _ => hi ψ)]
  simp_rw [← Finset.mul_sum, twist_pairPhase]
  by_cases h : g q * a x = g p * a y
  · have hmul (ξ : Ω) : w ξ * ((Fintype.card G : ℝ) * pairPhase z χ x y p q ξ) =
        (Fintype.card G : ℝ) * (w ξ * pairPhase z χ x y p q ξ) := mul_left_comm _ _ _
    simp only [ite_eq_left h, hmul, integral_const_mul]
  · simp [h]

end SarnakK.Frequency
