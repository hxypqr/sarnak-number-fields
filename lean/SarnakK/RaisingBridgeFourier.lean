module

public import SarnakK.HeckeBridgeCircleNorm

/-!
# Complex Fejér projection with one frequency shared by the family
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Vertical
open MeasureTheory AddCircle
open scoped Classical BigOperators ComplexConjugate

local notation "𝕋" => AddCircle (1:ℝ)
local notation "mC" => @haarAddCircle 1 inferInstance


theorem complex_shift (f : 𝕋 → ℂ) (k : ℤ) (t : 𝕋) :
    fourierCoeff (fun z => f (z+t)) k = fourier k t * fourierCoeff f k := by
  simp only [fourierCoeff,smul_eq_mul]
  rw [← integral_add_right_eq_self (μ := mC) (fun z => fourier (-k) z * f z) t,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [fourier_arg_add,← mul_assoc,mul_comm (fourier k t),mul_assoc (fourier (-k) z),
    ← fourier_add,neg_add_cancel,fourier_zero,mul_one]

theorem complex_sum {V : Type} (s : Finset V) (a : V → ℂ) (f : V → 𝕋 → ℂ)
    (hf : ∀ v, Continuous (f v)) (k : ℤ) :
    fourierCoeff (fun z => ∑ v ∈ s, a v * f v z) k =
      ∑ v ∈ s, a v * fourierCoeff (f v) k := by
  simp only [fourierCoeff,smul_eq_mul,Finset.mul_sum]
  rw [integral_finsetSum (f := fun v z => fourier (-k) z * (a v * f v z)) s (fun v _ => integrable_circle
    ((fourier (-k)).continuous.mul (continuous_const.mul (hf v))))]
  apply Finset.sum_congr rfl
  intro v _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  ring

variable {f : 𝕋 → ℂ} {W L ε : ℝ} {N : ℕ}

theorem complex_error (hf : Continuous f) (hW : 0 ≤ W)
    (hl : ∀ z, ‖f 0-f z‖ ≤ W * (L*‖fourier 1 z-1‖))
    (hε : 0 < ε) (hn : (L/ε)^2 ≤ (N:ℝ)) :
    ‖(N:ℂ)*f 0 - ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      fourierCoeff f ((j:ℤ)-i)‖ ≤ W*(N*(2*ε)) := by
  have hc : L^2/ε ≤ N*ε := by
    rw [div_pow,div_le_iff₀ (by positivity)] at hn
    rw [div_le_iff₀ hε,mul_assoc,← sq]
    exact hn
  have hh (z : 𝕋) : ‖(kernel N z:ℂ)*f 0 - (kernel N z:ℂ)*f z‖ ≤
      W*(kernel N z*ε+L^2/ε) := by
    have hp := kernel_nonneg N z
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp]
    have hu := mul_le_mul_of_nonneg_left ((hl z).trans
      (mul_le_mul_of_nonneg_left (young_bound hε _) hW)) hp
    have hv := mul_le_mul_of_nonneg_left (kernel_second N z)
      (by positivity : 0 ≤ L^2/(4*ε))
    have he : L^2/(4*ε)*4 = L^2/ε := by field_simp
    have hb : kernel N z * (ε+L^2/(4*ε)*‖fourier 1 z-1‖^2) ≤ kernel N z*ε+L^2/ε := by
      linarith only [hv,he]
    exact hu.trans ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left hb hW))
  have hk := Complex.continuous_ofReal.comp (kernel_continuous N)
  have h₀ : Integrable (fun z => (kernel N z:ℂ) * f 0) mC := integrable_circle (hk.mul continuous_const)
  have h₀' : Integrable (fun z => (kernel N z:ℂ) * f z) mC := integrable_circle (hk.mul hf)
  have h₁ : Integrable (fun z => kernel N z * ε) mC := integrable_circle ((kernel_continuous N).mul (continuous_const (y := ε)))
  have hi := (h₁.add (integrable_const (L^2/ε))).const_mul W
  have h := norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hh)
  change ‖∫ z, (kernel N z:ℂ)*f 0 - (kernel N z:ℂ)*f z ∂mC‖ ≤
    ∫ z, W*(kernel N z*ε+L^2/ε) ∂mC at h
  rw [integral_sub h₀ h₀',
    kernel_integral N hf,integral_mul_const,integral_complex_ofReal,kernel_mass,
    Complex.ofReal_natCast,integral_const_mul,integral_add h₁ (integrable_const _),
    integral_mul_const,kernel_mass,integral_const,probReal_univ,one_smul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hc]) hW)

theorem common_frequency {ι : Type} [Fintype ι] (f : ι → 𝕋 → ℂ) (w : ι → ℝ)
    (hf : ∀ a, Continuous (f a)) (hw : ∀ a, 0 ≤ w a)
    (hl : ∀ a z, ‖f a 0 - f a z‖ ≤ w a * (L*‖fourier 1 z-1‖))
    (hε : 0 < ε) (hN : 0 < N) (hn : (L/ε)^2 ≤ (N:ℝ)) :
    ∃ k : ℤ, k.natAbs < N ∧ (∑ a, ‖f a 0‖) ≤
      (N:ℝ)*(∑ a, ‖fourierCoeff (f a) k‖) + (∑ a, w a)*(2*ε) := by
  let R := Finset.range N
  let S (k : ℤ) := ∑ a, ‖fourierCoeff (f a) k‖
  let Y := (R ×ˢ R).image (fun p => (p.2:ℤ)-p.1)
  have hY : Y.Nonempty := Finset.Nonempty.image (Finset.Nonempty.product
    (Finset.nonempty_range_iff.mpr hN.ne') (Finset.nonempty_range_iff.mpr hN.ne')) _
  obtain ⟨k,hk,hmax⟩ := Y.exists_max_image S hY
  refine ⟨k,?_,?_⟩
  · obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hk
    simp only [Finset.mem_product,R,Finset.mem_range] at hij
    dsimp only
    omega
  have h (a) : (N:ℝ)*‖f a 0‖ ≤ (∑ i ∈ R, ∑ j ∈ R, ‖fourierCoeff (f a) ((j:ℤ)-i)‖) +
      w a*(N*(2*ε)) := by
    let U := ∑ i ∈ R, ∑ j ∈ R, fourierCoeff (f a) ((j:ℤ)-i)
    have hc : ‖U‖ ≤ ∑ i ∈ R, ∑ j ∈ R, ‖fourierCoeff (f a) ((j:ℤ)-i)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    have ht := norm_add_le_of_le hc (complex_error (hf a) (hw a) (hl a) hε hn)
    change ‖U + ((N:ℂ)*f a 0 - U)‖ ≤ _ at ht
    rwa [add_sub_cancel,norm_mul,Complex.norm_natCast] at ht
  have ht := Finset.sum_le_sum (s := Finset.univ) fun a _ => h a
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_comm] at ht
  have hb : (∑ i ∈ R, ∑ a, ∑ j ∈ R, ‖fourierCoeff (f a) ((j:ℤ)-i)‖) ≤ N*(N*S k) := by
    calc
      _ ≤ ∑ _i ∈ R, ∑ _j ∈ R, S k := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun j hj => hmax _ (Finset.mem_image.mpr
          ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,rfl⟩)
      _ = _ := by simp [R,nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hN : (0:ℝ) < N)
  refine (ht.trans (add_le_add_left hb _)).trans_eq ?_
  unfold S
  ring

end SarnakK.Vertical
