module

public import SarnakK.PlaneKHeisLocal

/-!
# Writing a bilinear phase as a lifted quadratic
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open Malcev Heisenberg
open scoped Classical BigOperators

variable {r D N : ℕ} {σ : ℝ} {f : ℤ → ℝ}

def entries (Q : Space r →ₗ[ℝ] Space r →ₗ[ℝ] ℝ) (i j : Fin r) :=
  Q (Pi.single i 1) (Pi.single j 1)

theorem split_basis (x : Space r) : ∑ i, x i • Pi.single i (1:ℝ) = x := by
  funext j
  simp [Finset.sum_apply,Pi.single_apply]

theorem bil_eq (Q : Space r →ₗ[ℝ] Space r →ₗ[ℝ] ℝ) (x y : Space r) :
    bil (entries Q) x y = Q x y := by
  conv_rhs => rw [← split_basis x,← split_basis y]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,bil,
    entries,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem grad_smul (Q : Fin r → Fin r → ℝ) (x : Space r) (a : ℝ) :
    grad Q (a • x) = a • grad Q x := by
  funext i
  simp only [grad,Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum,mul_left_comm a]

theorem affine_quad (Q : Space r →ₗ[ℝ] Space r →ₗ[ℝ] ℝ) (α t : Space r)
    (a u : ℝ) (k : Fin r → ℤ) :
    Q (a • α+t+embed k) (a • α+t+embed k) + a*u =
      Q t t + (Q α t+Q t α+u)*a + Q α α*a^2 +
        (∑ i, (a • grad (entries Q) α + grad (entries Q) t) i*k i) +
         ∑ i, ∑ j, entries Q i j * k i * k j := by
  let R := entries Q
  have he (v : Space r) : Q v v = quad R v := (bil_eq Q v v).symm
  rw [he,quad_add,grad_add,grad_smul,← he]
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  show _ + pair _ (embed k) + quad R (embed k) + a*u =
    _ + pair _ (embed k) + quad R (embed k)
  unfold R
  ring

theorem tent_period (hσ : 0 < σ) (hs : σ ≤ 1/4) (v : Space r) (k : Fin r → ℤ)
    (hv : ‖v+embed k‖ ≤ 1/2) {j : Fin r → ℤ} (hj : j ≠ k) :
    tent σ (v+embed j) = 0 := by
  refine tent_support hσ _ ?_
  by_contra! hh
  apply hj
  apply Heisenberg.distinct
  rw [← add_sub_add_left_eq_sub (embed j) (embed k) v]
  exact (norm_sub_le ..).trans_lt (by linarith)

theorem lifted_at (hσ : 0 < σ) (hs : σ ≤ 1/4) (α t : Space r)
    (Q : Space r →ₗ[ℝ] Space r →ₗ[ℝ] ℝ) (u : ℝ) (n : ℤ) (k : Fin r → ℤ)
    (hv : ‖(n:ℝ) • α+t+embed k‖ ≤ 1/2) :
    liftedQuadratic (fun j => (j:ℝ) • α + t)
      (fun j => (j:ℝ) • grad (entries Q) α + grad (entries Q) t)
      (fun j => Q t t+(Q α t+Q t α+u)*j+Q α α*(j:ℝ)^2) (entries Q) (tent σ) n =
    tent σ ((n:ℝ) • α+t+embed k) * Torus.phase (Q ((n:ℝ) • α+t+embed k)
      ((n:ℝ) • α+t+embed k) + (n:ℝ)*u) := by
  rw [liftedQuadratic,tsum_eq_single k]
  · rw [affine_quad]
    rfl
  intro j hj
  exact mul_eq_zero_of_left (tent_period hσ hs _ _ hv hj) _

end SarnakK.Hecke.CoordinateInverse.Derivative
