module

public import Mathlib

/-!
# An explicit central Fourier cutoff via the unnormalized Fejér kernel
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Vertical
open MeasureTheory AddCircle
open scoped Classical BigOperators ComplexConjugate

local notation "𝕋" => AddCircle (1:ℝ)
local notation "μ" => @haarAddCircle 1 inferInstance

def kernel (N : ℕ) (z : 𝕋) : ℝ := ‖∑ i ∈ Finset.range N, fourier (i:ℤ) z‖^2

theorem integrable_circle {E : Type} [NormedAddCommGroup E] {f : 𝕋 → E}
    (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem kernel_continuous (N : ℕ) : Continuous (kernel N) := by
  unfold kernel
  exact (continuous_finsetSum (Finset.range N) (fun i _ => (fourier (i:ℤ)).continuous)).norm.pow _

theorem kernel_nonneg (N : ℕ) (z : 𝕋) : 0 ≤ kernel N z := sq_nonneg _

theorem fourier_pow (i : ℕ) (z : 𝕋) : fourier (i:ℤ) z = fourier 1 z ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.cast_add,Nat.cast_one,fourier_add,ih,pow_succ]

theorem kernel_second (N : ℕ) (z : 𝕋) :
    kernel N z * ‖fourier 1 z - 1‖^2 ≤ 4 := by
  simp only [kernel,fourier_pow]
  rw [← mul_pow,← norm_mul,geom_sum_mul]
  have h : ‖fourier 1 z ^ N - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by
      rw [norm_pow,fourier_apply,Circle.norm_coe,one_pow,norm_one]
      norm_num)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)

theorem kernel_expand (N : ℕ) (z : 𝕋) :
    (kernel N z : ℂ) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, fourier (-((j:ℤ)-i)) z := by
  unfold kernel
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,Finset.sum_mul]
  simp only [Finset.mul_sum,neg_sub]
  simp only [sub_eq_add_neg,fourier_add,fourier_neg]

variable {f : 𝕋 → ℂ}

theorem kernel_integral (N : ℕ) (hf : Continuous f) :
    ∫ z, (kernel N z : ℂ) * f z ∂μ =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, fourierCoeff f ((j:ℤ)-i) := by
  have hi (i j : ℕ) : Integrable (fun z => fourier (-((j:ℤ)-i)) z * f z) μ :=
    integrable_circle ((fourier _).continuous.mul hf)
  simp only [kernel_expand,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hi i j)

theorem kernel_mass (N : ℕ) : ∫ z, kernel N z ∂μ = (N:ℝ) := by
  have he := kernel_integral N (@fourier (1:ℝ) 0).continuous
  rw [fourierCoeff_fourier] at he
  have hh : {x ∈ Finset.range N | x < N} = Finset.range N := by ext i; simp
  apply Complex.ofReal_injective
  simpa [fourier_zero,integral_complex_ofReal,Pi.single_apply,sub_eq_zero,hh] using he

end SarnakK.Vertical
