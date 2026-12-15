module

public import SarnakK.ShortTransfer

/-!
# Geometry of the overlap graph

A shared preimage of the two supports cancels in the difference of
the scaled centres. A loop would therefore give an algebraic integer
whose conjugates all have absolute value strictly less than one.
Only the two labels need to be integral for the latter argument.
-/

@[expose] public section
namespace SarnakK
open scoped NumberField

theorem overlap_coordinate {p q t z w : ℂ} {Q h : ℝ}
    (hp : ‖p‖ ≤ Q) (hq : ‖q‖ ≤ Q)
    (hz : ‖q * t - z‖ ≤ h) (hw : ‖p * t - w‖ ≤ h) :
    ‖p * z - q * w‖ ≤ 2 * Q * h := by
  have hQ := (norm_nonneg _).trans hp
  calc
    ‖p * z - q * w‖ = ‖q * (p * t - w) - p * (q * t - z)‖ := by
      congr 1
      ring
    _ ≤ ‖q * (p * t - w)‖ + ‖p * (q * t - z)‖ := norm_sub_le _ _
    _ ≤ Q * h + Q * h := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul hq hw (norm_nonneg _) hQ)
        (mul_le_mul hp hz (norm_nonneg _) hQ)
    _ = _ := by ring

variable {K : Type} [Field K] [NumberField K]
variable {p q m z w : 𝓞 K} {Q h : ℝ}

omit [NumberField K] in
theorem overlap_geometry
    (hp : ∀ φ : K →+* ℂ, ‖φ (p : K)‖ ≤ Q)
    (hq : ∀ φ : K →+* ℂ, ‖φ (q : K)‖ ≤ Q)
    (hz : ∀ φ : K →+* ℂ, ‖φ ((q*m : 𝓞 K) : K) - φ (z : K)‖ ≤ h)
    (hw : ∀ φ : K →+* ℂ, ‖φ ((p*m : 𝓞 K) : K) - φ (w : K)‖ ≤ h) :
    ∀ φ : K →+* ℂ, ‖φ ((p*z : 𝓞 K) : K) - φ ((q*w : 𝓞 K) : K)‖ ≤ 2 * Q * h := by
  intro φ
  change ‖φ ((p : K) * z) - φ ((q : K) * w)‖ ≤ _
  rw [map_mul, map_mul]
  apply overlap_coordinate (t := φ (m : K)) (hp φ) (hq φ)
  · rw [← map_mul]
    exact hz φ
  · rw [← map_mul]
    exact hw φ

/-- Arbitrary archimedean centres, including those outside the lattice. -/
theorem archimedean_overlap_no_loop {u v : (K →+* ℂ) → ℂ} {R : ℝ}
    (hne : p ≠ q) (hlarge : ∀ φ, R < ‖u φ‖)
    (hclose : ∀ φ : K →+* ℂ, ‖φ (p : K) * u φ - φ (q : K) * v φ‖ ≤ R) :
    u ≠ v := by
  intro he
  subst v
  apply hne
  apply sub_eq_zero.mp
  apply integral_eq_zero_of_small_conjugates
  intro φ
  have hlt : ‖φ ((p : K) - q)‖ * ‖u φ‖ < 1 * ‖u φ‖ := by
    rw [← norm_mul, map_sub, sub_mul, one_mul]
    exact (hclose φ).trans_lt (hlarge φ)
  exact lt_of_mul_lt_mul_right hlt (norm_nonneg _)

theorem overlap_no_loop (hne : p ≠ q)
    (hlarge : ∀ φ : K →+* ℂ, 2 * Q * h < ‖φ (z : K)‖)
    (hclose : ∀ φ : K →+* ℂ,
      ‖φ ((p*z : 𝓞 K) : K) - φ ((q*w : 𝓞 K) : K)‖ ≤ 2 * Q * h) :
    z ≠ w := by
  intro he
  refine archimedean_overlap_no_loop (u := fun φ => φ (z : K))
    (v := fun φ => φ (w : K)) hne hlarge ?_ ?_
  · intro φ
    have ht := hclose φ
    change ‖φ ((p : K) * z) - φ ((q : K) * w)‖ ≤ _ at ht
    rw [map_mul φ, map_mul φ] at ht
    exact ht
  · exact congrArg (fun x : 𝓞 K => fun φ : K →+* ℂ => φ (x : K)) he

end SarnakK
