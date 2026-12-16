module

public import SarnakK.CharBridgeHeight

/-! # Polynomial growth in the conductor implies the disk estimates for all polar modes -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

/-- A coarse conductor majorant on the fixed vertical strip. The ray condition
bounds the finite conductor by the norm of b𝓞. At infinity M bounds every
one-parameter character, including the radial frequency. -/
def conductorBound (K : Type) [Field K] [NumberField K] (b : ℕ) (M : ℝ) (s : ℂ) :=
  (b:ℝ)^(Module.finrank ℚ K) * (3 + M + |s.im|)^(Module.finrank ℚ K)

/-- Explicit analytic input for the pole-cleared Hecke functions.
Only polynomial dependence is required. No logarithmic-derivative or zero-count
hypothesis is part of this estimate. -/
def ConductorEstimate (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∃ m : ℕ, ∀ {b : ℕ}, 0 < b →
    ∀ φ : mixedEmbedding.mixedSpace K → ℂ, Angular φ → ∀ M : ℝ, 1 ≤ M → ArchHeight φ M →
    ∀ χ : HeckeCharacter K, MatchesRay b φ χ → ∀ D : Regularized χ,
    ∀ s : ℂ, s.re ∈ Icc (7/8) (25/8) →
      ‖D.F s‖ ≤ A * (conductorBound K b M s)^m

variable (K) in
private theorem conductor_compare
    {A M H : ℝ} {b m c : ℕ} (hA : 0 ≤ A) (hM : 1 ≤ M)
    (hb : 0 < b) (hH : 1 ≤ H)
    (hc : A*(M+6)^(dK*m) ≤ 2^c)
    (y : ℝ) (u : ℂ) (hu : ‖u‖ < 9/8) :
    A * (conductorBound K b (M*H) (⟨2,y⟩ + u))^m ≤
      (2*(b:ℝ)*(H+|y|))^((c+dK*m:ℕ):ℝ) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hT : 1 ≤ H+|y| := hH.trans (le_add_of_nonneg_right (abs_nonneg _))
  have hM' := zero_lt_one.trans_le hM
  have hH' := zero_lt_one.trans_le hH
  have hy : 3 + M*H + |(⟨2,y⟩ + u : ℂ).im| ≤ (M+6)*(H+|y|) := by
    change 3 + M*H + |y+u.im| ≤ _
    nlinarith [abs_add_le y u.im,Complex.abs_im_le_norm u,abs_nonneg y,
      mul_nonneg hM'.le (abs_nonneg y)]
  have hT' : 2 ≤ 2*(b:ℝ)*(H+|y|) :=
    (le_mul_of_one_le_right (by norm_num) hb').trans
      (le_mul_of_one_le_right (by positivity) hT)
  rw [conductorBound,← mul_pow,← pow_mul,Real.rpow_natCast,pow_add]
  calc
    _ ≤ A * ((M+6)*(2*(b:ℝ)*(H+|y|)))^(dK*m) := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ (b:ℝ) * (3 + M*H + |(⟨2,y⟩ + u : ℂ).im|)) ?_ (dK*m)) hA
      refine (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg b)).trans ?_
      nlinarith [show (0:ℝ) ≤ (b:ℝ)*((M+6)*(H+|y|)) by positivity]
    _ = (A * (M+6)^(dK*m)) * (2*(b:ℝ)*(H+|y|))^(dK*m) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hc.trans (pow_le_pow_left₀ (by norm_num) hT' _))
      (by positivity)

theorem ConductorEstimate.broad (h : ConductorEstimate K) : BroadGrowth K := by
  obtain ⟨A,hA,m,hc⟩ := h
  obtain ⟨M,hM,hφ⟩ := arch_height K
  obtain ⟨c,hc'⟩ := pow_unbounded_of_one_lt (A * (M+6)^(dK*m)) (by norm_num : (1:ℝ) < 2)
  refine ⟨(c+dK*m:ℕ),by positivity,?_⟩
  intro b hb φ ha χ hr D H hH hnear y u hu
  have hs : (⟨2,y⟩ + u : ℂ).re ∈ Icc (7/8) (25/8) := by
    change 7/8 ≤ 2+u.re ∧ 2+u.re ≤ 25/8
    constructor <;> linarith [Complex.abs_re_le_norm u,le_abs_self u.re, neg_le_abs u.re]
  exact (hc hb φ ha _ (one_le_mul_of_one_le_of_one_le hM hH)
    (hφ φ ha H hH hnear) χ hr D _ hs).trans
    (conductor_compare K hA hM hb hH hc'.le y u hu)

end SarnakK.Hecke