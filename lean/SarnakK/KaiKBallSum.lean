module

public import SarnakK.KaiKBallMean

/-!
# Averaging the von Mangoldt weight over a short centered box
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators
open OrdinaryLaw Frequency Metric

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "M" => mixedEmbedding.mixedSpace K


namespace BallSieve

theorem cardinal_upper (e : Coordinates K) {N : ℕ} (hN : 1 ≤ N)
    {D : Finset (𝓞 K)} (hD : D ⊆ centredBox e N) :
    (D.card:ℝ) ≤ 3^dK * (N:ℝ)^dK := by
  rw [← mul_pow]
  refine (Nat.cast_le.mpr (Finset.card_le_card hD)).trans ?_
  rw [centredBox_card,Nat.floor_natCast]
  exact_mod_cast Nat.pow_le_pow_left (by omega : 2*N+1 ≤ 3*N) dK

theorem cardinal_lower (e : Coordinates K) {N H : ℕ}
    (hH : (N:ℝ) ≤ H * Real.log (N:ℝ)^2) :
    (N:ℝ)^dK ≤ (centredBox e H).card * Real.log (N:ℝ)^(2*dK) := by
  rw [pow_mul,centredBox_card,Nat.floor_natCast,Nat.cast_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hH.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : H ≤ 2*H+1)) (sq_nonneg _))) _

theorem bilinear_log_saving (e : Coordinates K) {C : ℝ} (hc : 0 < C) {N H : ℕ}
    (hN : 1 ≤ N) (hL : 1 ≤ Real.log (N:ℝ))
    (hH : (N:ℝ) ≤ H * Real.log (N:ℝ)^2)
    {D : Finset (𝓞 K)} (hD : D ⊆ centredBox e N) (hA : centredBox e H ⊆ centredBox e N)
    (hs : ∀ x ∈ D, ∀ y ∈ centredBox e H, x+y ∈ centredBox e N)
    (f : 𝓞 K → ℝ)
    (hf : boxUniformity (centredBox e N) 2 f ≤ C / Real.log (N:ℝ)^(2*dK+1)) :
    |∑ x ∈ D, ∑ y ∈ centredBox e H, f (x+y)| ≤
      C * ((6:ℝ)^dK)^2 * (N:ℝ)^dK / Real.log (N:ℝ) * (centredBox e H).card := by
  have hn : 1 ≤ ⌊(N:ℝ)⌋₊ := by simpa using hN
  let _ : Fintype (ModRing K (2*classScale N)) := @Fintype.ofFinite _
    (modRing_finite K (by unfold classScale; omega))
  have ht := bilinear_box (centered_embedding e N hn) hD hA hs f
  rw [card_modRing,Nat.cast_pow,classScale,Nat.floor_natCast,
    show 2*(3*N) = 6*N by ring,Nat.cast_mul,Nat.cast_ofNat,mul_pow] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_right hf (sq_nonneg _)).trans ?_)
  have he := cardinal_lower e hH
  have hl := zero_lt_one.trans_le hL
  calc
    _ = C * ((6:ℝ)^dK)^2 * (N:ℝ)^dK / Real.log (N:ℝ) *
        ((N:ℝ)^dK / Real.log (N:ℝ)^(2*dK)) := by
      rw [pow_succ (Real.log (N:ℝ))]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos hl _)).mpr he) (by positivity)

theorem smoothed {e : Coordinates K} (h : CramerSaving e) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ H : ℕ, (N:ℝ) ≤ H * Real.log (N:ℝ)^2 → centredBox e H ⊆ centredBox e N →
      ∀ D : Finset (𝓞 K), D ⊆ centredBox e N →
      (∀ x ∈ D, ∀ y ∈ centredBox e H, x+y ∈ centredBox e N) →
      |(∑ x ∈ D, ∑ y ∈ centredBox e H, principalMangoldt (x+y)) -
        (D.card:ℝ) * ((centredBox e H).card * (dedekindZeta_residue K)⁻¹)| ≤
        C * (N:ℝ)^dK / Real.log (N:ℝ) * (centredBox e H).card := by
  have hd : 0 < dK := Module.finrank_pos
  obtain ⟨C,hC,hu⟩ := h 2 (by omega) (2*dK+1) (by omega)
  refine ⟨C * ((6:ℝ)^dK)^2 + 3^dK,by positivity,?_⟩
  filter_upwards [hu,model_average e 1,eventually_ge_atTop 1,
    logN_tendsto.eventually (eventually_ge_atTop 1)] with N hN hm hn hl H hH ha D hD hs
  let f := primeModel K (cutoff N)
  let Z := (dedekindZeta_residue K)⁻¹
  let A := centredBox e H
  have h₁ := bilinear_log_saving e hC hn hl hH hD ha hs _ hN
  simp only [Finset.sum_sub_distrib] at h₁
  refine (abs_sub_le _ (∑ x ∈ D, ∑ y ∈ A, f (x+y)) _).trans ?_
  rw [add_mul,add_div,add_mul]
  refine add_le_add h₁ ?_
  rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (fun x _ => hm H hH x)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,pow_one]
  refine (mul_le_mul_of_nonneg_right (cardinal_upper e hn hD)
    (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hl)) (by positivity))).trans_eq ?_
  ring

end BallSieve
end SarnakK.PrimeClasses.Kai
