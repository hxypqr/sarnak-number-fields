module

public import SarnakK.RowBridgeChecks
public import SarnakK.LawEntropyRecord
public import SarnakK.PrefixBridgeBudget

/-!
# Paying for the public period and the full suffix alphabet
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {A : RowAnalysis e} {S : EntropySlots K} {b : S.Tuple}
    {lo up : EntropyState e R U} {T : Finset (𝓞 K)} {ε : ℝ}
    (D : RowChecks A S b lo up T ε)

set_option maxHeartbeats 1000000 in
theorem RowChecks.room
    (hp : Pairwise (fun i j => IsCoprime (S.ideals i) (S.ideals j)))
    {q : Ideal (𝓞 K)} {W t H Z : ℝ} (hW : 1 ≤ W) (ht : 1 ≤ t)
    (hH : 1 ≤ H) (hz : 1 ≤ Z)
    (hD : 2 * (Module.finrank ℚ K : ℝ) * Real.log 4 ≤ t)
    (hs : H ≤ D.H) (hZ : D.Z ≤ 2 * Z)
    (hq : Real.log (Ideal.absNorm q) ≤ t * (H * Real.log (2*H)))
    (hw : up.budget ≤ W) :
    Real.log (Ideal.absNorm q) + (up.budget + S.logResidues b) ≤ t * prefixRoom H Z W := by
  have hH' := hH.trans hs
  have hZ' := (mul_pos (by norm_num : (0:ℝ)<2) D.norm_pos).trans_le D.right
  have h₁ : S.logResidues b ≤ t * (Z / H^12) := by
    refine (D.alphabet hp).trans ?_
    calc
      _ ≤ (Module.finrank ℚ K : ℝ) * (Real.log 4 * ((2 * Z) / H^12)) := by
        have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
        gcongr
      _ = 2 * (Module.finrank ℚ K : ℝ) * Real.log 4 * (Z / H^12) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hD (by positivity)
  have h₂ := hw.trans (le_mul_of_one_le_left (zero_le_one.trans hW) ht)
  have h₃ := mul_nonneg (zero_le_one.trans ht)
    (Real.log_nonneg (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 2) hz) hH))
  unfold prefixRoom
  linarith only [hq,h₁,h₂,h₃]

end SarnakK.OrdinaryLaw
