module

public import SarnakK.PlaneKRatio

/-!
# Exact extraction of one global character for all the windows
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

variable {L X H β c M : ℝ} {e : Coordinates K} {k R : ℕ}
    {ι : Type} {x : ι → 𝓞 K} {I : ι → Set (𝓞 K)}

/-- A single row in radians, evaluated on the translated mixed logarithm. -/
def localWave (W : J → ℝ) (z n : 𝓞 K) : ℂ :=
  Circle.exp (∑ j, W j * logCoord (atCentre z n) j)

theorem localWave_unit (W : J → ℝ) (z n : 𝓞 K) : ‖localWave W z n‖ = 1 :=
  Circle.norm_coe _

theorem localWave_add (U W : J → ℝ) (z n : 𝓞 K) :
    localWave (U+W) z n = localWave U z n * localWave W z n := by
  simp only [localWave,Pi.add_apply,add_mul,Finset.sum_add_distrib,Circle.exp_add,Circle.coe_mul]

theorem scaled_localWave {W : J → ℝ} (hw : ∀ j, |W j| ≤ 1) (hL : 0 < L) (hX : 0 < X)
    (hH : 0 < H) (hh : H ≤ X) {z y n : 𝓞 K} (hz : z ∈ annulus K L X)
    (hy : y ≠ 0 ∧ ‖(atCentre z y).val-1‖ ≤ 1/2)
    (hn : n ≠ 0 ∧ ‖(atCentre z n).val-1‖ ≤ 1/2) :
    ‖localWave W z y - localWave W z n‖ ≤ (2*dK*L:ℝ)/H * ‖arch K y - arch K n‖ := by
  refine (chart_wave_diff (K:=K) zero_le_one hw hy.2 hn.2).trans ?_
  rw [one_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (centre_diff hL hX hz hy.1 hn.1) (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg _)).trans ?_
  have h := div_le_div_of_nonneg_left hL.le hH hh
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (by norm_num : (0:ℝ) ≤ 2))
      (Nat.cast_nonneg _)).trans_eq ?_
  ring

set_option maxHeartbeats 1100000 in
theorem factor_row (w : CutWindows e x I L X H β c k)
    (hL : 0 < L) (hX : 0 < X) (hH : 0 < H) (hh : H ≤ X)
    (hsmall : ∀ i, ∀ n ∈ I i, n ≠ 0 ∧ ‖(atCentre (x i) n).val-1‖ ≤ 1/2)
    {W : J → ℝ} (hm : 0 ≤ M) (hw : ∀ j, |W j| ≤ M)
    (hR : 8*(4+2*(dK:ℝ)*(M+1)) ≤ X^R) :
    ∃ (α : 𝓞 K → ℂ) (g : ι → 𝓞 K → ℂ), CommonPhase α X R ∧
      SlowFactor I g H (2*dK*L) ∧ ∀ i, ∀ n ∈ I i, localWave W (x i) n = α n * g i n := by
  obtain ⟨U,γ,hu,hγ⟩ := row_character (K:=K) W
  obtain ⟨α,hα,he⟩ := height_common hm hw hu hγ hR
  let b := fun i => (((γ (embedUnit (x i)))⁻¹:Circle):ℂ)
  let g := fun i n => b i * localWave (W-U) (x i) n
  have hb : ∀ i, ‖b i‖ = 1 := fun _ => Circle.norm_coe _
  refine ⟨α,g,hα,⟨?_,?_⟩,?_⟩
  · intro i n _
    simp only [g,norm_mul,hb,localWave_unit,mul_one,le_refl]
  · intro i n hn y hy
    unfold g
    rw [← mul_sub,norm_mul,hb,one_mul]
    exact scaled_localWave hu hL hX hH hh (w.centre i) (hsmall i y hy) (hsmall i n hn)
  intro i n hn
  have he' : localWave U (x i) n = b i * α n := by
    rw [localWave,← hγ,atCentre,map_mul,map_inv,Circle.coe_mul,he n (hsmall i n hn).1]
  calc
    _ = localWave (U+(W-U)) (x i) n := by rw [add_sub_cancel]
    _ = _ := by rw [localWave_add,he']; unfold g; ring

end SarnakK.PrimeTransfer.ArchPeriod
