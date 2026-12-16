module

public import SarnakK.PlaneKCubicOrbit
public import SarnakK.RealizeKPeriodicWave

/-!
# Realizing a localized cubic phase on a finite additive group

The test complexity is uniform in the coefficients of the real
trilinear, bilinear, linear and constant terms. The group has
dimension (r+1)² for a chart with r frequencies. No condition on
the order of the translation element is needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Cubic
open Malcev PrimeTransfer Heisenberg
open scoped Classical BigOperators

variable {r D : ℕ}

open _root_.SarnakK.Hecke.CoordinateInverse.Derivative
open Derivative.Lattice
open Derivative.Periodic (logs logs_half)

variable {G : Type} [AddCommGroup G] [Fintype G]
  (χ : Fin r → AddChar G ℂ) (a z : G)

theorem log_lift (n : ℤ) :
    ∃ k : Fin r → ℤ, logs χ (a+n • z) = affine (logs χ a) (logs χ z) n + embed k := by
  have h (i) : Torus.phase (logs χ (a+n • z) i) =
      Torus.phase (affine (logs χ a) (logs χ z) n i) := by
    simp only [logs,affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Torus.phase_add,
      angle_phase,AddChar.map_add_eq_mul,AddChar.map_zsmul_eq_zpow]
    rw [mul_comm (n:ℝ),phase_zpow,angle_phase]
  choose k hk using fun i => phase_equal (h i)
  exact ⟨k,funext hk⟩

variable (c : ℝ) (L : V r →ₗ[ℝ] ℝ) (B : Form r) (T : Tri r)

theorem chart_test (ψ : V r → ℂ) {K : ℝ} (hk : 0 ≤ K)
    (hb : ∀ v, ‖ψ v‖ ≤ 1) (hs : ∀ v, 1/4 < ‖v‖ → ψ v = 0)
    (hl : ∀ v w, ‖ψ v-ψ w‖ ≤ K*‖v-w‖) (hd : K+100*((r:ℝ)+1)^3 ≤ D) :
    ∃ R ≤ D, ∃ U : Table R 3 D, ∃ F : U.G → ℂ, U.BoundedTest F ∧
      ∃ g : ℤ → U.G, U.Adapted g ∧ ∀ n,
        F (g n) = Torus.phase (cubic c L B T (logs χ (a+n • z))) * ψ (logs χ (a+n • z)) := by
  have hh := table_room hk hd
  refine ⟨dim r,by omega,table hh,wave (residual T) ψ,
    wave_test hs (residual_lip T) hk hb hl hd,
    orbit c L B (integralPart T) (logs χ a) (logs χ z),
    adapted _ _ _ _ _ _ hh,fun n => ?_⟩
  obtain ⟨k,hk⟩ := log_lift χ a z n
  rw [hk]
  exact jet_wave c L B T hs _ k (hk ▸ logs_half χ _)

theorem tent_test {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4)
    (hd : ρ⁻¹+100*((r:ℝ)+1)^3 ≤ D) :
    ∃ R ≤ D, ∃ U : Table R 3 D, ∃ F : U.G → ℂ, U.BoundedTest F ∧
      ∃ g : ℤ → U.G, U.Adapted g ∧ ∀ n,
        F (g n) = Torus.phase (cubic c L B T (logs χ (a+n • z))) * tent ρ (logs χ (a+n • z)) :=
  chart_test χ a z c L B T (tent ρ) (by positivity) (tent_norm hρ)
    (fun v hv => tent_support hρ v (hρ'.trans hv.le)) (tent_lip hρ) hd

end SarnakK.Hecke.CoordinateInverse.Cubic
