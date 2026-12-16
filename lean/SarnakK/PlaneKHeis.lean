module

public import SarnakK.PlaneKHeisOrbit

/-!
# Realization of a localized quadratic phase on a lifted torus

The horizontal lift and all linear coefficients may have arbitrary
size. The only coefficient restriction is on the quadratic form in
the integer lift parameters. The Lipschitz bound is independent of
the linear coefficients.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open Malcev Heisenberg
open scoped Classical BigOperators

variable {r D : ℕ}

def liftedQuadratic (x L : ℤ → Fin r → ℝ) (P : ℤ → ℝ) (Q : Fin r → Fin r → ℝ)
    (χ : (Fin r → ℝ) → ℂ) (n : ℤ) : ℂ :=
  ∑' k : Fin r → ℤ, χ (x n + fun i => (k i:ℝ)) * Torus.phase
    (P n + (∑ i, L n i*k i) + ∑ i, ∑ j, Q i j * k i * k j)

theorem heisenberg_test (x L : ℤ → Fin r → ℝ) (P : ℤ → ℝ) (Q : Fin r → Fin r → ℝ)
    (χ : (Fin r → ℝ) → ℂ) (K : ℝ)
    (hx : ∀ n, x (n+2)-x (n+1) = x (n+1)-x n)
    (hL : ∀ n, L (n+2)-L (n+1) = L (n+1)-L n)
    (hp : ∀ n, P (n+3)-3*P (n+2)+3*P (n+1)-P n = 0)
    (hq : ∀ i j, |Q i j| ≤ 1) (hk : 0 ≤ K)
    (hχ : ∀ v, ‖χ v‖ ≤ 1) (hs : ∀ v, 1/4 < ‖v‖ → χ v = 0)
    (hl : ∀ v w, ‖χ v-χ w‖ ≤ K*‖v-w‖) (hd : K+100*((r:ℝ)+1)^2 ≤ D) :
    ∃ T : Table (r+r+1) 2 D, ∃ F : T.G → ℂ, T.BoundedTest F ∧
      ∃ g : ℤ → T.G, T.Adapted g ∧ ∀ n, F (g n) = liftedQuadratic x L P Q χ n := by
  let y := fun n => L n - grad Q (x n)
  let z := fun n => P n - quad Q (x n)
  have hy : AffineSteps y := AffineSteps.adjust hx hL Q
  have hz : QuadSteps z := QuadSteps.adjust hp hx Q
  have hh := table_room hk hd
  refine ⟨table hh,wave Q χ,wave_test hs hq hk hχ hl hd,path x y z,adapted hh hx hy hz,?_⟩
  intro n
  refine tsum_congr fun k => ?_
  change χ (x n + embed k) * Torus.phase (z n + pair (y n) (embed k) +
      quad Q (x n + embed k)) = χ (x n + embed k) *
    Torus.phase (P n + pair (L n) (embed k) + quad Q (embed k))
  simp only [y,z,pair_sub_left,quad_add]
  congr 2
  abel

end SarnakK.Hecke.CoordinateInverse.Derivative
