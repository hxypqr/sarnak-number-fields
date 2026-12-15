module

public import SarnakK.BoxReplacement
public import SarnakK.LatticeMean

/-!
# A linear phase on one lattice cube

Reduction modulo twice the side length preserves every difference on the
cube. The ambient group therefore has exactly twice as many points per
coordinate as the original cube. The phase need not descend to that group.
-/

@[expose] public section
namespace SarnakK
open scoped NumberField Classical BigOperators

theorem cube_phase_bound {K : Type} [Field K] [NumberField K]
    (e : Coordinates K) {h : ℕ} (hh : 0 < h) (m : ℕ) (hm : 2 ≤ m)
    (f : 𝓞 K → ℝ) (ψ : 𝓞 K → ℂ)
    (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y) (hu : ∀ x, ‖ψ x‖ = 1) :
    ‖(∑ x ∈ cube e h, ψ x * (f x : ℂ)) / ((cube e h).card : ℂ)‖ ≤
      (2 : ℝ) ^ Module.finrank ℚ K * boxUniformity (cube e h) m f := by
  letI : Fintype (ModRing K (2 * h)) :=
    @Fintype.ofFinite _ (modRing_finite K (by positivity : 0 < 2 * h))
  have hb := box_twisted_sum (preservesDiff_cube e (H := h) (q := 2 * h) le_rfl)
    m hm f ψ hψ hu
  rw [norm_div, Complex.norm_natCast, card_modRing, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_ofNat, mul_pow] at hb
  rw [norm_div, Complex.norm_natCast, card_cube, Nat.cast_pow]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ (2 : ℝ) ^ Module.finrank ℚ K))
  field_simp

end SarnakK
