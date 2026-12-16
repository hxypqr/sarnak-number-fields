module

public import SarnakK.PlaneKUnitProduct

/-!
# Integrating nearly symmetric phases along lattice coordinates

Symmetrize the chosen angles along the ordered basis. This produces a
global real quadratic form. The only approximation is the product of
the pointwise defects evaluated at the supplied integer coefficients.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open Malcev
open scoped Classical BigOperators

variable {r N D C : ℕ} {ρ : ℝ} {f : ℤ → ℝ}

variable {d : ℕ}

def halfForm (a : Fin d → Space r →ₗ[ℝ] ℝ) (θ : Fin d → Fin d → ℝ) :
    Space r →ₗ[ℝ] Space r →ₗ[ℝ] ℝ :=
  ∑ i, ∑ j, (θ i j/2) • ((a i).smulRight (a j))

theorem halfForm_apply (a : Fin d → Space r →ₗ[ℝ] ℝ) (θ : Fin d → Fin d → ℝ)
    (v w : Space r) :
    halfForm a θ v w = ∑ i, ∑ j, θ i j/2 * (a i v * a j w) := by
  simp only [halfForm,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,smul_eq_mul]

theorem halfForm_polar (a : Fin d → Space r →ₗ[ℝ] ℝ) (θ : Fin d → Fin d → ℝ)
    (hs : ∀ i j, θ i j = θ j i) (v w : Space r) :
    halfForm a θ (v+w) (v+w) - halfForm a θ v v - halfForm a θ w w =
      ∑ i, ∑ j, θ i j * (a i v * a j w) := by
  have he : halfForm a θ w v = halfForm a θ v w := by
    rw [halfForm_apply,halfForm_apply,Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hs j i,mul_comm (a j w)]
  simp only [map_add,LinearMap.add_apply,he]
  rw [show halfForm a θ v v + halfForm a θ v w +
      (halfForm a θ v w + halfForm a θ w w) - halfForm a θ v v - halfForm a θ w w =
        2*halfForm a θ v w by ring,halfForm_apply]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem symmetric_quadratic (a : Fin d → (Fin r → ℝ) →ₗ[ℝ] ℝ)
    (z : Fin d → Fin d → ℂ) (hz : ∀ i j, ‖z i j‖ = 1) :
    ∃ Q : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) →ₗ[ℝ] ℝ,
    ∀ (v w : Fin r → ℝ) (m n : Fin d → ℤ) (ε : ℝ), 0 ≤ ε →
      (∀ i, a i v = (m i:ℝ)) → (∀ i, a i w = (n i:ℝ)) →
      (∀ i j, ‖(z i j)^(m i*n j) - (z j i)^(m i*n j)‖ ≤ ε) →
      ‖Torus.phase (Q (v+w) (v+w) - Q v v - Q w w) -
        ∏ i, ∏ j, (z i j)^(m i*n j)‖ ≤ (d:ℝ)^2*ε := by
  choose t ht using fun i j => phase_surjective (hz i j)
  let θ (i j : Fin d) := t (min i j) (max i j)
  have hs (i j : Fin d) : θ i j = θ j i := by unfold θ; rw [min_comm,max_comm]
  refine ⟨halfForm a θ,?_⟩
  intro v w m n ε hε hm hn h
  rw [halfForm_polar a θ hs]
  simp only [hm,hn,← Int.cast_mul,phase_sum,phase_zpow]
  let x (i j : Fin d) := Torus.phase (θ i j) ^ (m i*n j)
  let y (i j : Fin d) := (z i j)^(m i*n j)
  have hx (i j) : ‖x i j‖ = 1 := by simp [x,norm_zpow,Torus.phase_norm]
  have hy (i j) : ‖y i j‖ = 1 := by simp [y,norm_zpow,hz]
  have he (i j) : ‖x i j - y i j‖ ≤ ε := by
    rcases le_total i j with hi|hi
    · simp only [x,y,θ,min_eq_left hi,max_eq_right hi,ht,sub_self,norm_zero,hε]
    simp only [x,y,θ,min_eq_right hi,max_eq_left hi,ht]
    rw [norm_sub_rev]
    exact h i j
  have he' (i) : ‖(∏ j, x i j) - (∏ j, y i j)‖ ≤ d*ε := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      product_distance (hx i) (hy i) (he i) Finset.univ
  have hh := product_distance (fun i => product_norm (hx i) Finset.univ)
    (fun i => product_norm (hy i) Finset.univ) he' Finset.univ
  simpa only [Finset.card_univ,Fintype.card_fin,← mul_assoc,← sq] using hh

end SarnakK.Hecke.CoordinateInverse.Derivative
