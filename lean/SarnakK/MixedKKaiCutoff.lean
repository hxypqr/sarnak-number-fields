module

public import SarnakK.MixedKKaiSaving

/-!
# A dyadic Cramér cutoff in the range of Kai §5

The truncation depth is the binary logarithm of the cutoff. Its square is
small compared with the logarithm of the box radius.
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


def depth (N : ℕ) : ℕ := ⌊Real.log (N:ℝ) ^ (1/10:ℝ)⌋₊

def cutoff (N : ℕ) : ℕ := 2^depth N

theorem log_rpow_bound {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ≤ x ^ a := by
  have h := ((isLittleO_log_rpow_atTop ha).const_mul_left C).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [h,eventually_gt_atTop 0] with x hx hx'
  simpa only [Real.norm_eq_abs,one_mul,abs_of_pos (Real.rpow_pos_of_pos hx' a)] using
    (le_trans (le_abs_self _) hx)

theorem rpow_gap {a b : ℝ} (h : a < b) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * x ^ a ≤ x ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually
    (eventually_ge_atTop C),eventually_gt_atTop 0] with x hx hx'
  rw [show b = (b-a)+a by ring,Real.rpow_add hx']
  exact mul_le_mul_of_nonneg_right hx (by positivity)

theorem logN_tendsto : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem cutoff_spec :
    ∀ᶠ N : ℕ in atTop,
    let L := Real.log (N:ℝ)
    let Y := L ^ (1/10:ℝ)
    let Q := (cutoff N:ℝ)
    1 ≤ Y ∧ (depth N:ℝ) ≤ Y ∧ Y ≤ 4*Real.log Q ∧ Real.log (Q+2) ≤ 3*Y := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10) |>.comp
    logN_tendsto).eventually (eventually_ge_atTop 2)] with N h
  let Y := Real.log (N:ℝ) ^ (1/10:ℝ)
  change 2 ≤ Y at h
  have hu : (depth N:ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hl : Y < (depth N:ℝ)+1 := Nat.lt_floor_add_one _
  have hQ : (cutoff N:ℝ) = 2^depth N := by simp [cutoff]
  have hQ₁ : (1:ℝ) ≤ cutoff N := hQ.symm ▸ one_le_pow₀ (by norm_num)
  have he : Real.log (cutoff N:ℝ) = (depth N:ℝ)*Real.log 2 := by rw [hQ,Real.log_pow]
  have ht : Real.log ((cutoff N:ℝ)+2) ≤ Real.log (4*(cutoff N:ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by linarith),show (4:ℝ) = 2^2 by norm_num,
    Real.log_pow,he] at ht
  norm_num at ht
  change 1 ≤ Y ∧ _ ≤ Y ∧ Y ≤ _ ∧ _ ≤ 3*Y
  refine ⟨by linarith,hu,?_,?_⟩
  · rw [he]
    nlinarith [Real.log_two_gt_d9]
  nlinarith [Real.log_two_lt_d9]

/-- The project takes primes ≤ Q, so the strict inequality convention
in the paper uses the parameter Q+1. -/
theorem cutoff_range :
    ∀ᶠ N : ℕ in atTop, Real.exp (Real.log (N:ℝ) ^ (1/100:ℝ)) < (cutoff N:ℝ)+1 ∧
      (cutoff N:ℝ)+1 < Real.exp (Real.log (N:ℝ) ^ (1/3:ℝ)) := by
  filter_upwards [cutoff_spec,logN_tendsto.eventually
    (rpow_gap (by norm_num : (1/100:ℝ)<1/10) 5),logN_tendsto.eventually
    (rpow_gap (by norm_num : (1/10:ℝ)<1/3) 4),logN_tendsto.eventually
    (eventually_gt_atTop 0)] with N h h₁ h₂ h₃
  obtain ⟨hy,_,hl,hu⟩ := h
  have hp : (0:ℝ) < cutoff N := by unfold cutoff; positivity
  constructor
  · refine lt_trans ?_ (lt_add_one (cutoff N:ℝ))
    rw [← Real.lt_log_iff_exp_lt hp]
    change 5 * Real.log (N:ℝ) ^ (1/100:ℝ) ≤ Real.log (N:ℝ) ^ (1/10:ℝ) at h₁
    linarith
  refine lt_trans (show (cutoff N:ℝ)+1 < (cutoff N:ℝ)+2 by linarith) ?_
  rw [← Real.log_lt_iff_lt_exp (by positivity)]
  change 4 * Real.log (N:ℝ) ^ (1/10:ℝ) ≤ Real.log (N:ℝ) ^ (1/3:ℝ) at h₂
  linarith

end SarnakK.PrimeClasses.Kai
