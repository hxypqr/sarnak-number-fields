module

public import SarnakK.MixedKHigher
public import SarnakK.PlaneKSize

/-!
# Two adjacent derivative bounds in logarithmic coordinates

The constants of the polynomial coordinates may be arbitrarily large.
Only their nonconstant coefficients enter the estimates.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open Flatten Filter MvPolynomial SimLift OrdinaryLaw
open scoped ContDiff

def mixedOrder (k s : ℕ) := 2*(2*k+s+1)

theorem ordered_eval_le (e : Coordinates K) (z : 𝓞 K) (T : ℝ) (P : MvPolynomial J ℝ)
    (n : ℕ) (α : Fin (n+1) → J) (u : J → ℝ) :
    ∃ i β, |ordered (fun v => eval (chartTime e z T v) P) (n+1) α u| ≤
      |liftedJet e z T P i n β u| := by
  let f := fun v => eval (chartTime e z T v) P
  have hf : ContDiff ℝ ∞ f := smooth_eval _ (chartTime_smooth e z T)
  obtain ⟨i,β,hβ⟩ := ordered_as_gradient (liftedPhase e z T P) n α
  refine ⟨i,β,?_⟩
  rw [liftedJet,← hβ]
  change |ordered f (n+1) α u| ≤ |ordered (fun v => 2*Real.pi*f v) (n+1) α u|
  rw [ordered_const_mul hf,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])

theorem mixed_coordinate (e : Coordinates K) (L : ℝ) (s k : ℕ) :
    let l := mixedOrder k s
    ∀ᶠ X : ℝ in atTop, ∀ {T : ℝ}, 1 ≤ T → X ≤ T^2 →
      ∀ z ∈ annulus K L X, ∀ P : MvPolynomial J ℝ, P.totalDegree ≤ s →
      (∀ a, a ≠ 0 → |P.coeff a| ≤ X^k) →
      let f := fun v => eval (chartTime e z T v) P
      (∀ β u, ‖u‖ ≤ T → |ordered f (l+2) β u| ≤ (X^k)⁻¹) ∧
      (∀ γ u, ‖u‖ ≤ T → T*|ordered f (l+3) γ u| ≤ (X^k)⁻¹) := by
  intro l
  obtain ⟨C,hc,h⟩ := liftedJet_bound e L s (l+2)
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop (1:ℝ)] with X hC hx
  intro T ht hT z hz P hd hp f
  have hx' := zero_lt_one.trans_le hx
  have ht' := zero_lt_one.trans_le ht
  have h₀ : (C*X^k*X^s)*X^k ≤ X^(2*k+s+1) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ X^k))
      (by positivity : 0 ≤ X^s)) (by positivity : 0 ≤ X^k)).trans_eq ?_
    rw [← pow_succ',← pow_add,← pow_add]
    congr 1
    omega
  have h₁ : X^(2*k+s+1) ≤ T^(l+2) := by
    refine (pow_le_pow_left₀ hx'.le hT _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ ht (by unfold l mixedOrder; omega)
  have h₂ : C*X^k*X^s / T^(l+2) ≤ (X^k)⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact h₀.trans h₁
  have hh := h hx ht' (by positivity : 0 < X^k) z hz P hd hp
  constructor
  · intro β u hu
    obtain ⟨i,α,hα⟩ := ordered_eval_le e z T P (l+1) β u
    exact (hα.trans (hh i _ (by omega) _ u hu)).trans h₂
  intro γ u hu
  obtain ⟨i,α,hα⟩ := ordered_eval_le e z T P (l+2) γ u
  refine le_trans (mul_le_mul_of_nonneg_left (hα.trans (hh i _ le_rfl _ u hu)) ht'.le)
    (le_trans (le_of_eq ?_) h₂)
  rw [pow_succ T (l+2)]
  field_simp

end SarnakK.PrimeTransfer.ArchPeriod
