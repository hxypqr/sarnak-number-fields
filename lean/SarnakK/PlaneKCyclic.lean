module

public import SarnakK.PlaneKCyclicLift

/-!
# From a Bohr-localized Fourier coefficient to an interval correlation

The character contributes a linear term. Translation contributes a
constant phase which disappears from the norm. The lift absorbs any
integral carry in the centered logarithms.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open Malcev Heisenberg
open scoped Classical BigOperators

variable {r D N : ℕ} {σ : ℝ} {f : ℤ → ℝ}

local notation "G" => ZMod (2*N)
variable [NeZero N]

theorem local_of_cyclic (y : G) (χ : AddChar G ℂ) (v : G → Fin r → ℝ)
    (Q : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) →ₗ[ℝ] ℝ)
    (hD : 0 < D) (hr : r ≤ D) (hσ : (D:ℝ)⁻¹ ≤ σ) (hs : σ ≤ 1/4)
    (hv : ∀ x i, |v x i| ≤ 1/2)
    (ha : ∀ x z i, ∃ k : ℤ, v (x+z) i = v x i + v z i + (k:ℝ))
    (hc : (D:ℝ)⁻¹ ≤ ‖coefficient (fun z =>
      cyclic N f (y+z) * Torus.phase (Q (v z) (v z)) * tent σ (v z)) χ‖) :
    LocalQuadratic D N f := by
  obtain ⟨u,hu⟩ := Torus.cyclic_phase χ
  let t := v (-y)
  let α := v 1
  let b := grad (entries Q) α
  let c := grad (entries Q) t
  let p₀ := Q t t
  let p₁ := Q α t + Q t α + u 0
  let p₂ := Q α α
  let W := liftedQuadratic (fun n => (n:ℝ) • α + t) (fun n => (n:ℝ) • b + c)
    (fun n => p₀+p₁*n+p₂*(n:ℝ)^2) (entries Q) (tent σ)
  let w (z : G) := Torus.phase (Q (v z) (v z)) * tent σ (v z) * χ z
  have hw (n : ℤ) : w (modMap N n-y) = W n * χ (-y) := by
    obtain ⟨k,hk⟩ := translate_lift y v ha n
    have hh : ‖(n:ℝ) • α+t+embed k‖ ≤ 1/2 := by
      rw [show (n:ℝ) • α+t+embed k = v (modMap N n-y) from hk.symm]
      exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i =>
        (Real.norm_eq_abs _).le.trans (hv _ i)
    have he : χ (modMap N n-y) = Torus.phase ((n:ℝ)*u 0) * χ (-y) := by
      rw [sub_eq_add_neg,χ.map_add_eq_mul]
      exact congrArg (fun z => z*χ (-y)) (hu n).symm
    have h₀ : 0 < σ := lt_of_lt_of_le (by positivity) hσ
    have hW : W n = tent σ (v (modMap N n-y)) *
        Torus.phase (Q (v (modMap N n-y)) (v (modMap N n-y)) + (n:ℝ)*u 0) := by
      rw [hk]
      exact lifted_at h₀ hs α t Q (u 0) n k hh
    rw [hW,Torus.phase_add]
    unfold w
    rw [he]
    ring
  have he : coefficient (fun z =>
      cyclic N f (y+z) * Torus.phase (Q (v z) (v z)) * tent σ (v z)) χ =
      ((𝔼 n ∈ positiveInterval N, (f n:ℂ)*W n) * χ (-y))/2 := by
    calc
      _ = 𝔼 z, cyclic N f (y+z) * w z := by
        refine Finset.expect_congr rfl fun z _ => ?_
        unfold w; ring
      _ = _ := by
        rw [shifted_weight y w f,Finset.expect_mul]
        congr 1
        exact Finset.expect_congr rfl fun n _ => by rw [hw,mul_assoc]
  refine ⟨r,hr,σ,hσ,hs,α,t,b,c,p₀,p₁,p₂,entries Q,?_⟩
  rw [he,norm_div,norm_mul,χ.norm_apply,mul_one,Complex.norm_ofNat] at hc
  exact hc.trans (div_le_self (norm_nonneg _) (by norm_num))

end SarnakK.Hecke.CoordinateInverse.Derivative
