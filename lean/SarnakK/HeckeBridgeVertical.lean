module

public import SarnakK.HeckeBridgeFejer

/-!
# A large deviation forces a bounded nonzero vertical frequency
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

def coeff (f : 𝕋 → ℝ) (k : ℤ) := fourierCoeff (fun z => (f z:ℂ)) k

def mean (f : 𝕋 → ℝ) := ∫ z, f z ∂μ

theorem coeff_zero (f : 𝕋 → ℝ) : coeff f 0 = (mean f:ℂ) := by
  simp [coeff,mean,fourierCoeff,integral_complex_ofReal]

variable {f : 𝕋 → ℝ} {L ε u : ℝ} {N : ℕ}

theorem young_bound (hε : 0 < ε) (x : ℝ) :
    L*x ≤ ε + L^2/(4*ε)*x^2 := by
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (L*x-2*ε)]

theorem kernel_average (N : ℕ) (hf : Continuous f)
    (hl : ∀ z, f 0 - f z ≤ L*‖fourier 1 z - 1‖) (hε : 0 < ε) :
    (N:ℝ)*f 0 ≤ (∫ z, kernel N z*f z ∂μ) + N*ε + L^2/ε := by
  have h (z : 𝕋) : kernel N z*f 0 ≤ kernel N z*f z + kernel N z*ε + L^2/ε := by
    have hp := kernel_nonneg N z
    have hu := mul_le_mul_of_nonneg_left ((hl z).trans (young_bound hε _)) hp
    have hv := mul_le_mul_of_nonneg_left (kernel_second N z)
      (by positivity : 0 ≤ L^2/(4*ε))
    have he : L^2/(4*ε)*4 = L^2/ε := by field_simp
    linarith only [hu,hv,he]
  have hk := kernel_continuous N
  have h₁ : Integrable (fun z => kernel N z*f z) μ := integrable_circle (hk.mul hf)
  have h₂ : Integrable (fun z => kernel N z*ε) μ := integrable_circle (hk.mul (g := fun _ => ε) continuous_const)
  have hsum : Integrable (fun z => kernel N z*f z + kernel N z*ε) μ := h₁.add h₂
  have h₃ := integral_mono (integrable_circle (hk.mul (g := fun _ => f 0) continuous_const))
    ((h₁.add h₂).add (integrable_const (L^2/ε))) h
  change (∫ z, kernel N z*f 0 ∂μ) ≤
    ∫ z, kernel N z*f z + kernel N z*ε + L^2/ε ∂μ at h₃
  rwa [integral_add hsum (integrable_const _),integral_add h₁ h₂,
    integral_mul_const,integral_mul_const,integral_const,probReal_univ,one_smul,kernel_mass] at h₃

theorem kernel_off_diagonal (hf : Continuous f) (hu : 0 ≤ u)
    (h : ∀ k : ℤ, k ≠ 0 → |k| < (N:ℤ) → ‖coeff f k‖ ≤ u) :
    (∫ z, kernel N z*f z ∂μ) ≤ (N:ℝ)*mean f + N*(N*u) := by
  let s := Finset.range N
  let a (i j : ℕ) := if j = i then (mean f:ℂ) else 0
  have hd : (∑ i ∈ s, ∑ j ∈ s, a i j) = (↑N:ℂ)*mean f := by
    rw [Finset.sum_congr (g := fun _ => (mean f:ℂ)) rfl
      (fun i hi => by simp [a,hi])]
    simp [s,nsmul_eq_mul]
  have ho (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) :
      ‖coeff f ((j:ℤ)-i) - a i j‖ ≤ u := by
    by_cases he : j = i
    · simpa only [a,he,ite_true,sub_self,coeff_zero,norm_zero] using hu
    unfold a
    rw [ite_eq_right he,sub_zero]
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    exact h _ (by omega) (by rw [abs_lt]; omega)
  have he : Complex.ofReal (∫ z, kernel N z*f z ∂μ) =
      ∑ i ∈ s, ∑ j ∈ s, coeff f ((j:ℤ)-i) := by
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
    exact kernel_integral N (Complex.continuous_ofReal.comp hf)
  have hb : |(∫ z, kernel N z*f z ∂μ) - N*mean f| ≤ N*(N*u) := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_natCast,he,← hd,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => (N:ℝ)*u) (fun i hi => ?_)).trans_eq
      (by simp [s,nsmul_eq_mul])
    rw [← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (ho i hi)).trans_eq
      (by simp [s,nsmul_eq_mul]))
  linarith only [(le_abs_self _).trans hb]

def cutoff (L ε : ℝ) := ⌈(L / ε)^2⌉₊ + 1

theorem cutoff_pos (L ε : ℝ) : 0 < cutoff L ε := Nat.succ_pos _

theorem cutoff_bound (L ε : ℝ) : (cutoff L ε : ℝ) ≤ (L/ε)^2 + 2 := by
  rw [cutoff,Nat.cast_add,Nat.cast_one]
  linarith only [Nat.ceil_lt_add_one (sq_nonneg (L/ε))]

theorem frequency (hf : Continuous f) (hL : ∀ z, f 0 - f z ≤ L*‖fourier 1 z - 1‖)
    (hε : 0 < ε) (hlarge : mean f + 3*ε < f 0) :
    ∃ k : ℤ, k ≠ 0 ∧ |k| < (cutoff L ε:ℤ) ∧ ε/(cutoff L ε:ℝ) < ‖coeff f k‖ := by
  by_contra! h
  let N := cutoff L ε
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (cutoff_pos _ _)
  have hu := kernel_off_diagonal (N := N) hf (div_nonneg hε.le hp.le) h
  rw [mul_div_cancel₀ ε hp.ne'] at hu
  have hc : L^2/ε ≤ N*ε := by
    have h₁ : (L / ε)^2 ≤ (N:ℝ) := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr (Nat.le_succ _))
    rw [div_pow,div_le_iff₀ (by positivity)] at h₁
    rw [div_le_iff₀ hε,mul_assoc,← sq]
    exact h₁
  linarith only [mul_lt_mul_of_pos_left hlarge hp,hu,hc,kernel_average N hf hL hε]

end SarnakK.Vertical
