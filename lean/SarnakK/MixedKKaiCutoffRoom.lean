module

public import SarnakK.MixedKKaiCutoff

/-!
# Logarithmic savings on both sides of the truncation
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


def truncation (N : ℕ) : ℝ := ((cutoff N:ℝ)+2)^(2 * depth N+1)

theorem cutoff_room (A : ℕ) :
    ∀ᶠ N : ℕ in atTop,
    Real.log (N:ℝ)^A ≤ cutoff N ∧ truncation N * Real.log (N:ℝ)^A ≤ N := by
  filter_upwards [cutoff_spec,logN_tendsto.eventually
    (log_rpow_bound (by norm_num : (0:ℝ)<1/10) (4*A)),
    logN_tendsto.eventually (rpow_gap (by norm_num : (1/5:ℝ)<1) 10),
    logN_tendsto.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
    with N h hlog hs hL hN
  let L := Real.log (N:ℝ)
  let Y := L ^ (1/10:ℝ)
  obtain ⟨hy,ht,hl,hu⟩ := h
  change 1 ≤ Y at hy
  change (depth N:ℝ) ≤ Y at ht
  change Y ≤ 4 * Real.log (cutoff N:ℝ) at hl
  change Real.log ((cutoff N:ℝ)+2) ≤ 3*Y at hu
  change 4*A * Real.log L ≤ Y at hlog
  change 10 * L^(1/5:ℝ) ≤ L^(1:ℝ) at hs
  change 0 < L at hL
  rw [Real.rpow_one,show L^(1/5:ℝ) = Y^2 by
    unfold Y
    rw [← Real.rpow_mul_natCast hL.le]
    norm_num] at hs
  have hQ : (0:ℝ) < cutoff N := by unfold cutoff; positivity
  constructor
  · rw [← Real.log_le_log_iff (pow_pos hL A) hQ,Real.log_pow]
    linarith
  unfold truncation
  change ((cutoff N:ℝ)+2)^(2 * depth N+1) * L^A ≤ _
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  have h' := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 2*depth N+1 by positivity)
  change _ ≤ L
  nlinarith

theorem cutoff_tendsto : Tendsto cutoff atTop atTop := by
  have h : Tendsto (fun N => (cutoff N:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ logN_tendsto
    filter_upwards [cutoff_room 1] with N h
    simpa using h.1
  exact tendsto_natCast_atTop_iff.mp h

theorem cutoff_le : ∀ᶠ N : ℕ in atTop, cutoff N ≤ N := by
  filter_upwards [cutoff_room 0] with N h
  have hs := h.2
  rw [pow_zero,mul_one] at hs
  have ht : (cutoff N:ℝ) ≤ truncation N := by
    unfold truncation
    exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_self_pow₀ (by linarith : (1:ℝ) ≤ cutoff N+2) (by omega))
  exact_mod_cast ht.trans hs

theorem small_class (hw : 2 ≤ w) : w < 2 * classModulus w := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (w/2) (by omega)
  let t : Small w := ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩⟩
  have hd : p ∣ classModulus w := Finset.dvd_prod_of_mem
    (fun p : Small w => p.val) (Finset.mem_univ t)
  have := Nat.le_of_dvd (classModulus_pos w) hd
  omega

theorem sieve_room (m : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      ((cutoff N:ℝ)+2)^(depth N+1)*(m+1) < N ∧
      ∀ w, 2 ≤ w → (classModulus w:ℝ) ≤ 2*Real.log (N:ℝ) →
        w ≤ cutoff N ∧ (classModulus w:ℝ) ≤ cutoff N+2 := by
  filter_upwards [cutoff_room 2,cutoff_room 1,logN_tendsto.eventually
    (eventually_gt_atTop ((m:ℝ)+4))] with N h₂ h₁ hL
  change (m:ℝ)+4 < Real.log (N:ℝ) at hL
  constructor
  · have h₀ := h₁.2
    rw [pow_one] at h₀
    refine lt_of_lt_of_le ?_ h₀
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ cutoff N+2) (by omega))
      (by linarith) (by positivity) (by unfold truncation; positivity)
  intro w hw hq
  have hl := h₂.1
  have ht : (w:ℝ) < 2 * classModulus w := by exact_mod_cast small_class hw
  have hh : 4 * Real.log (N:ℝ) ≤ cutoff N := by nlinarith
  exact ⟨by exact_mod_cast (show (w:ℝ) ≤ cutoff N by linarith),by linarith⟩

end SarnakK.PrimeClasses.Kai
