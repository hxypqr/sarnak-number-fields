module

public import SarnakK.MixedKKaiScale

/-!
# From box uniformity and elementary model counts to Kai's cube estimates

The only uniformity norms here are on a full centered box. No progression or
affine system occurs in the hypothesis on the von Mangoldt weight.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


open OrdinaryLaw

/-- Full-box specialization of the first estimate in Kai, Corollary 9.2,
for a chosen sequence of model weights. -/
def BoxSaving (e : Coordinates K) (F : ℕ → 𝓞 K → ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ A : ℕ, 2 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    boxUniformity (centredBox e N) r (fun x => principalMangoldt x - F N x) ≤
      C / Real.log (N:ℝ) ^ A

/-- Counting the model on the fixed CRT classes of cube parameters. -/
def ModelCounts (e : Coordinates K) (F : ℕ → 𝓞 K → ℝ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ A : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ w : ℕ, 2 ≤ w → (classModulus w:ℝ) ≤ 2 * Real.log (N:ℝ) →
    ∀ b : CubeSpace (𝓞 K) m, ‖realParameters e b‖ ≤ (N:ℝ) →
    ∀ S : Finset (Finset (Fin m)),
      |weighted (centredBox e N) w S b (F N) - mainValue e w S b N| ≤
        (Real.log (N:ℝ) ^ A)⁻¹ * (classScale N:ℝ)^(dK*(m+1))

theorem exp_window {i : ℕ} {R : ℝ} (h : 2^i ≤ R) :
    1 ≤ ⌊R⌋₊ ∧ (i:ℝ) ≤ 2 * Real.log (⌊R⌋₊:ℝ) := by
  have hn : 2^i ≤ ⌊R⌋₊ := Nat.le_floor (by exact_mod_cast h)
  have hl := Real.log_le_log (by positivity : (0:ℝ) < 2^i)
    (show (2:ℝ)^i ≤ (⌊R⌋₊:ℝ) by exact_mod_cast hn)
  rw [Real.log_pow] at hl
  refine ⟨le_trans (by positivity : 0 < (2:ℕ)^i) hn, ?_⟩
  nlinarith [Real.log_two_gt_d9]

theorem small_square {L : ℝ} (k i : ℕ) (hL : 8 ≤ L)
    (hi : 0 < i) (hi' : (i:ℝ) ≤ 2 * L) :
    8 * (L^(k+4))⁻¹ * L^k ≤ ((i:ℝ)⁻¹)^2 := by
  have h : 0 < L := by linarith
  rw [pow_add,inv_pow]
  field_simp
  nlinarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ i) hi' 2,
    mul_le_mul_of_nonneg_left (show 32 ≤ L^2 by nlinarith) (sq_nonneg L)]

theorem absorb_saving {L B C U : ℝ} (r k : ℕ)
    (hL : 0 < L) (hB : 0 ≤ B) (hC : B*C ≤ L)
    (hu : U ≤ C / L^(k*r + (k+4) + 1)) :
    B * U * (L^k)^r ≤ (L^(k+4))⁻¹ := by
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hB)
    (by positivity)) ?_
  rw [← pow_mul,pow_add L (k*r+(k+4)),pow_add L (k*r)]
  field_simp
  exact hC

theorem BoxSaving.quantitative (e : Coordinates K) {F : ℕ → 𝓞 K → ℝ}
    (hbox : BoxSaving e F) (hcounts : ModelCounts e F) (k : ℕ)
    (hsup : ∀ᶠ N : ℕ in atTop, ∀ x ∈ centredBox e N,
      |principalMangoldt x| ≤ Real.log (N:ℝ)^k ∧ |F N x| ≤ Real.log (N:ℝ)^k) :
    QuantitativeKai e := by
  intro m hm
  have hr : 1 ≤ 2^m - 1 := by
    have h : 1 < (2:ℕ)^m := one_lt_pow₀ (by decide) (by omega)
    omega
  obtain ⟨C,hC,hU⟩ := hbox (2^m-1) hr (k*(2^m-1) + (k+4) + 1) (by omega)
  let B := (2:ℝ)^m * (2:ℝ)^(dK*(m+1))
  have hlog : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀,h₀⟩ := eventually_atTop.1 (hsup.and (hU.and ((hcounts m hm (k+4)).and
    (hlog.eventually (eventually_ge_atTop (max 8 (B*C)))))))
  filter_upwards [eventually_gt_atTop 0, (tendsto_pow_atTop_atTop_of_one_lt
    (by decide : 1 < (2:ℕ))).eventually (eventually_ge_atTop N₀)] with i hi hi'
  intro R hR w hw hw' b hb
  have hn : N₀ ≤ ⌊R⌋₊ := hi'.trans (Nat.le_floor (by exact_mod_cast hR))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h₀ _ hn
  obtain ⟨hL,hLC⟩ := max_le_iff.1 h₄
  have hp := exp_window hR
  specialize h₃ w hw ((show (classModulus w:ℝ) ≤ i by exact_mod_cast hw').trans hp.2) b hb
  have he : centredBox e (⌊R⌋₊:ℝ) = centredBox e R := by
    ext x
    simp only [mem_centredBox,Nat.floor_natCast]
  rw [he] at h₁ h₂
  simp only [he,mainValue,classBody,classScale,Nat.floor_natCast] at h₃
  refine centered_scale e hm hp.1 w b (g:=F ⌊R⌋₊)
    (one_le_pow₀ (by linarith : 1 ≤ Real.log (⌊R⌋₊:ℝ)) (n:=k))
    (fun x hx => (h₁ x hx).1) (fun x hx => (h₁ x hx).2) ?_ h₃ hi
    (small_square k i hL hi hp.2)
  rw [mul_right_comm ((2:ℝ)^m)]
  exact absorb_saving _ k (by linarith) (by positivity) hLC h₂

end SarnakK.PrimeClasses.Kai
