module

public import SarnakK.PlaneKPullback
public import SarnakK.RowSignUnit
public import SarnakK.RaisingBridgeRescale

/-!
# Top derivatives of the corrected phase

Normalizing the centre by X keeps it in a compact set. Each ordered
derivative of a phase in the logarithmic chart then gains a power of T⁻¹.
No estimate of the constant coefficient is needed.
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


open SimLift MvPolynomial OrdinaryLaw Flatten Horizontal
open scoped ContDiff

theorem normalized_bound {ι : Type} [Fintype ι] {s : ℕ} {X B : ℝ}
    (hX : 1 ≤ X) (hB : 0 ≤ B) {P : MvPolynomial ι ℝ} (hd : P.totalDegree ≤ s)
    (hc : ∀ a, a ≠ 0 → |P.coeff a| ≤ B) :
    ∀ x, ‖x‖ ≤ 1 → |eval x (rescale 0 X (P-C (P.coeff 0)))| ≤ termCount ι s * B * X^s := by
  intro x hx
  rw [rescale_eval,zero_add]
  refine coefficient_bound ((totalDegree_sub_C_le ..).trans hd) hB hX ?_ ?_
  · intro a
    by_cases ha : a = 0
    · simpa [ha] using hB
    simpa [coeff_C,ha,Ne.symm ha] using hc a ha
  rw [_root_.norm_smul,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hX)]
  exact mul_le_of_le_one_right (zero_le_one.trans hX) hx

theorem logarithmic_scale (e : Coordinates K) (z : 𝓞 K) (T : ℝ) {X : ℝ}
    (hX : X ≠ 0) (P : MvPolynomial J ℝ) :
    liftedPhase e z T P = fun u =>
      1 * (2*Real.pi * eval
        ((arch_time_coordinates e).choose ((X⁻¹ • arch K z) * expValue K (T⁻¹ • u)))
        (rescale 0 X (P-C (P.coeff 0)))) + 2*Real.pi*(P.coeff 0) := by
  funext u
  rw [rescale_eval,zero_add,smul_mul_assoc,map_smul,smul_inv_smul₀ hX,map_sub,eval_C,
    liftedPhase,chartTime]
  ring

set_option maxHeartbeats 1600000 in
theorem liftedJet_bound (e : Coordinates K) (L : ℝ) (s d : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {X T B : ℝ}, 1 ≤ X → 0 < T → 0 < B →
      ∀ z ∈ annulus K L X, ∀ P : MvPolynomial J ℝ, P.totalDegree ≤ s →
      (∀ a, a ≠ 0 → |P.coeff a| ≤ B) →
      ∀ i n, n ≤ d → ∀ α u, ‖u‖ ≤ T →
        |liftedJet e z T P i n α u| ≤ (A*B*X^s)/T^(n+1) := by
  let Φ := fun (a : V) (u : J → ℝ) => (arch_time_coordinates e).choose (a * expValue K u)
  have hΦ : ContDiff ℝ ∞ (Function.uncurry Φ) :=
    (arch_time_coordinates e).choose.contDiff.comp
      (contDiff_fst.mul ((expValue_smooth K).comp contDiff_snd))
  obtain ⟨A,hA,hbound⟩ := bounded_pullback hΦ (max L 1) s d
  have hp := termCount_pos J s
  have ha := zero_lt_one.trans_le hA
  refine ⟨A*termCount J s,by positivity,?_⟩
  intro X T B hx ht hb z hz P hd hc i n hn α u hu
  have hX := zero_lt_one.trans_le hx
  let a := X⁻¹ • arch K z
  have ha' : ‖a‖ ≤ max L 1 := (mixedBand_size
    ((mixedBand_iff_annulus hX).mpr hz)).trans (le_max_left _ _)
  let Q := rescale 0 X (P-C (P.coeff 0))
  have hq := (rescale_degree 0 X _).trans ((totalDegree_sub_C_le P (P.coeff 0)).trans hd)
  have hu' : ‖T⁻¹ • u‖ ≤ max L 1 := by
    rw [_root_.norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
    exact ((inv_mul_le_iff₀ ht).mpr (by simpa using hu : ‖u‖ ≤ T * 1)).trans (le_max_right _ _)
  have hh := hbound a ha' Q hq _ (by positivity : 0 < termCount J s * B * X^s)
    (normalized_bound hx hb.le hd hc) i n hn α _ hu'
  have hs : ContDiff ℝ ∞ (fun v => 2*Real.pi * eval (Φ a v) Q) :=
    contDiff_const.mul (smooth_eval _ (hΦ.comp (contDiff_const.prodMk contDiff_id)))
  rw [liftedJet,logarithmic_scale e z T hX.ne']
  rw [gradientJet_rescale hs 1 T⁻¹,one_mul,abs_mul,abs_of_pos (by positivity : 0 < (T⁻¹)^(n+1))]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  rw [inv_pow,div_eq_mul_inv]
  ring

end SarnakK.PrimeTransfer.ArchPeriod
