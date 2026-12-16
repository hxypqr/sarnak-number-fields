module

public import SarnakK.KaiKBallSingle

/-!
# A short translated box for the one-point model

The truncation and the sieve level are chosen at the larger ambient
scale. The center of the local tests can vary freely. Comparing the
empty and the single-vertex tests replaces volume by cardinality.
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
local notation "M" => mixedEmbedding.mixedSpace K

namespace BallSieve
variable (e : Coordinates K)

def mass (H : ℕ) : ℝ := volume.real (classBody e 0 (0 : CubeSpace (𝓞 K) 0) H)

theorem card_error {H : ℕ} (hH : 1 < H) :
    |((centredBox e H).card:ℝ) - mass e H| ≤ mass e H * (loss dK 0 / H) := by
  have hs := subset_error e 0 singleton (0 : CubeSpace (𝓞 K) 0) ∅ (by simp) (N := H)
    (by simpa [classModulus_zero] using hH)
  have hc : (latticeDomain K (centredBox e H) 0 (0 : CubeSpace (𝓞 K) 0)).card =
      (centredBox e H).card := domain_card K _
  simpa [hc,classModulus_zero,mass] using hs

def price (K : Type) [Field K] [NumberField K] :=
  volume.real (cubeBody (Module.finrank ℚ K) 0) * (3:ℝ)^Module.finrank ℚ K

theorem price_nonneg : 0 ≤ price K := by unfold price; positivity

theorem mass_le {H : ℕ} (hH : 0 < H) :
    mass e H ≤ price K * (centredBox e H).card := by
  refine (class_volume_le e 0 (0 : CubeSpace (𝓞 K) 0) hH).trans ?_
  rw [price,centredBox_card,classScale,Nat.floor_natCast,Nat.cast_pow,Nat.cast_mul,
    Nat.cast_ofNat,mul_assoc,← mul_pow,Nat.zero_add,mul_one]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 3)) _) measureReal_nonneg
  exact_mod_cast (by omega : H ≤ 2*H+1)

private theorem compare_shift {V Z W T L D F J P : ℝ}
    (hV : 0 ≤ V) (hJ : 0 ≤ J) (hD : 1 ≤ D) (hL : 0 < L)
    (hW : |W| ≤ 1) (hs : |Z-V*W| ≤ V * (J * (D/L) + F))
    (hc : |T-V| ≤ V * (J/L)) :
    |P*Z-T*(P*W)| ≤ |P| * (V * (2*J * (D/L) + F)) := by
  rw [mul_left_comm T P,← mul_sub,abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sub_le _ (V*W) _).trans ?_) (abs_nonneg _)
  rw [← sub_mul,abs_mul,abs_sub_comm V]
  refine le_trans (add_le_add hs ((mul_le_of_le_one_right (abs_nonneg _) hW).trans hc)) ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hV
  have ht := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hD hL.le) hJ
  rw [← mul_div_assoc,mul_one] at ht
  linarith

theorem shifted_bound (x : 𝓞 K) {N H : ℕ} (hH : 1 < H)
    (h : ((cutoff N:ℝ)+2)^(depth N+1) < H) :
    |(∑ y ∈ centredBox e H, primeModel K (cutoff N) (x+y)) -
      (centredBox e H).card * (dedekindZeta_residue K)⁻¹| ≤
      |primeModel K (cutoff N) 1| * (mass e H * (2 * loss dK 0 * (truncation N/H) +
        2 * Real.exp (2 * ∑ p ∈ sievePrimes (cutoff N), a K 0 singleton (base x) p) /
          (2:ℝ)^depth N)) := by
  have hs := sieved_error_shift e 0 singleton 0 (base x) (Q:=cutoff N) (k:=depth N) (N:=H)
    (by rw [classModulus_zero,Nat.cast_one]; linarith [Nat.cast_nonneg (α:=ℝ) (cutoff N)])
    (by simpa using h)
  rw [sum_model,← single_product K (base x) (cutoff N)]
  exact compare_shift (V:=mass e H) measureReal_nonneg (loss_nonneg _ _)
    (by unfold truncation; exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (cutoff N)]))
    (Nat.cast_pos.mpr (by omega)) (survival_product 0 singleton (base x) _) hs (card_error e hH)

end BallSieve
end SarnakK.PrimeClasses.Kai
