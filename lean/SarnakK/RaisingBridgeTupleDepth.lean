module

public import SarnakK.RaisingBridgeTuplePeriod

/-!
# Clipping the ordered mark by the number of available labels

Only the first mixed moment of the label count and the ordered
density is needed to bound the clipping loss.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

namespace Ordered

variable {P : Finset (𝓞 K)} {J : ℕ}

def depth (P : Finset (𝓞 K)) (x : 𝓞 K) : ℝ :=
  ∑ p ∈ P, if p ∣ x then 1 else 0

omit [NumberField K] in
theorem depth_nonneg (P : Finset (𝓞 K)) (x : 𝓞 K) : 0 ≤ depth P x :=
  Finset.sum_nonneg fun _ _ => by split <;> simp

omit [NumberField K] in
theorem depth_mono (P : Finset (𝓞 K)) {x y : 𝓞 K} (h : x ∣ y) : depth P x ≤ depth P y := by
  refine Finset.sum_le_sum fun p _ => ?_
  split
  next h' => rw [ite_eq_left (h'.trans h)]
  split <;> simp

theorem mass_le_depth (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hn : P.Nonempty)
    (J : ℕ) (x : 𝓞 K) : ‖orderedMass P J x‖ ≤ (depth P x / realMass P)^J := by
  have hm := realMass_pos hn hp
  induction J generalizing x with
  | zero => simp [orderedMass]
  | succ J ih =>
    let r := (depth P x / realMass P)^J
    rw [norm_succ,pow_succ]
    calc
      _ ≤ ∑ p ∈ P, (if p ∣ x then (1:ℝ) else 0) * (r / realMass P) := by
        refine Finset.sum_le_sum fun p h => ?_
        by_cases hd : p ∣ x
        · rw [ite_eq_left hd,ite_eq_left hd,one_mul]
          refine div_le_div_of_nonneg_right ((ih _).trans ?_) hm.le
          have he : quotient p x ∣ x := by
            obtain ⟨m,rfl⟩ := hd
            rw [quotient_mul (prime_sign (hp p h)).1]
            exact dvd_mul_left _ _
          exact pow_le_pow_left₀ (div_nonneg (depth_nonneg _ _) hm.le)
            (div_le_div_of_nonneg_right (depth_mono P he) hm.le) _
        simp [hd]
      _ = _ := by rw [← Finset.sum_mul]; unfold r depth; ring

def clipped (P : Finset (𝓞 K)) (J : ℕ) (W : ℝ) (x : 𝓞 K) : ℝ :=
  min (‖orderedMass P J x‖) W

theorem clipped_bounds (P : Finset (𝓞 K)) (J : ℕ) {W : ℝ} (hw : 0 ≤ W) (x : 𝓞 K) :
    0 ≤ clipped P J W x ∧ clipped P J W x ≤ W :=
  ⟨le_min (norm_nonneg _) hw,min_le_right _ _⟩

theorem clip_loss (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hn : P.Nonempty)
    {R W : ℝ} (hr : 0 < R) (hw : (R/realMass P)^J ≤ W) (x : 𝓞 K) :
    |‖orderedMass P J x‖ - clipped P J W x| ≤ depth P x * ‖orderedMass P J x‖ / R := by
  have hm := realMass_pos hn hp
  have hd := depth_nonneg P x
  unfold clipped
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
  rcases le_total (depth P x) R with h|h
  · have ht := ((mass_le_depth hp hn J x).trans
      (pow_le_pow_left₀ (div_nonneg hd hm.le) (div_le_div_of_nonneg_right h hm.le) J)).trans hw
    rw [min_eq_left ht,sub_self]
    positivity
  have hw' : 0 ≤ W := le_trans (by positivity) hw
  refine (sub_le_self _ (le_min (norm_nonneg _) hw')).trans ?_
  rw [le_div_iff₀ hr,mul_comm]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

end Ordered
end SarnakK.PrimeTransfer
