module

public import SarnakK.PlaneKSubgraph
public import SarnakK.PlaneKResidual
public import SarnakK.DetectKFlatRound

/-!
# Horizontal approximation with controlled residual coefficients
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


open SimLift MarkGraph Flatten OrdinaryLaw Filter MvPolynomial MixedCentral

theorem scaled_row {s k m p q : ℕ} {X : ℝ} (hx : 1 ≤ X) (hq : (q:ℝ) ≤ X^m)
    {W : J → ℝ}
    (hw : ∀ j, |W j| ≤ X^rowPower (m+p+1) (2*(k+s+1)) (k+s+1)) :
    ‖fun j => (q:ℝ)/(2*Real.pi)*W j‖ ≤ X^coordHeight s k m p := by
  have hx' := zero_lt_one.trans_le hx
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)/(2*Real.pi))]
  have hπ : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  refine (mul_le_mul ((div_le_self (by positivity) hπ).trans hq) (hw j)
    (abs_nonneg _) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hx (by dsimp only [coordHeight]; omega)

set_option maxHeartbeats 1400000 in
theorem approximate_vertex {e : Coordinates K} {x : 𝓞 K} {T X U : ℝ}
    {s k m p D q : ℕ} {W : J → ℝ} {P R : MvPolynomial J ℝ}
    (hx : 2 ≤ X) (hd : 2 ≤ (D:ℝ)) (hdx : (D:ℝ) ≤ X) (hi : (dK:ℝ) ≤ D)
    (hu : 0 ≤ U) (hu' : U ≤ D) (hq : 0 < q) (hq' : q ≤ D^m)
    (hcount : termCount J s ≤ X) (ht : ‖rawTime e x‖ ≤ X^2)
    (h : RowCorrection P R q s k X)
    (hf : Flat (liftedJet e x T (P-R)) (2*(k+s+1)) ((D:ℝ)^(m+p+1))
      ((D:ℝ)^derivativePower (m+p+1) (2*(k+s+1))) W) :
    ∃ Q : MvPolynomial J ℤ, Q.totalDegree ≤ s ∧
      (∀ a, |(C (q:ℝ)*P - realPoly Q).coeff a| ≤ X^coordHeight s k m p) ∧
      ∀ u, ‖u‖ ≤ U → |(q:ℝ)*eval (chartTime e x T u) P -
        eval (chartTime e x T u) (realPoly Q) -
        pair (fun j => (q:ℝ)/(2*Real.pi) * W j) u| ≤ (D:ℝ)^coordLoss s k m p := by
  obtain ⟨Q,hQ,he,hd',hc⟩ := h
  have hqD : (q:ℝ) ≤ (D:ℝ)^m := by exact_mod_cast hq'
  obtain ⟨n,_,hdeg,hbound⟩ := flat_round hf (by positivity) hu (hu'.trans
    (le_self_pow₀ (by linarith) (by omega : m+p+1 ≠ 0))) hq he hQ
  have herr := coord_error (l:=coordLoss s k m p) (j:=derivativePower (m+p+1) (2*(k+s+1)))
    hd hi hu hu' hqD (by dsimp only [coordLoss]; omega)
  refine ⟨Q+C n,hdeg,?_,fun u hu => (hbound u hu).trans herr⟩
  have h₀ := (hbound 0 (by simpa using hu)).trans herr
  have htime : chartTime e x T 0 = rawTime e x := by
    rw [chartTime,smul_zero,expValue_zero,mul_one]
    exact (arch_time_coordinates e).choose_spec _
  simp only [htime,Pi.zero_apply,mul_zero,Finset.sum_const_zero,sub_zero] at h₀
  have hQ' : realPoly (Q+C n) = realPoly Q+C (n:ℝ) := by
    rw [realPoly,map_add,map_C]
    rfl
  rw [hQ',← he,← sub_sub,← mul_sub]
  refine residual_coeff (j:=coordLoss s k m p) (m:=m) hx hcount ht (Nat.cast_nonneg _)
    (hqD.trans (pow_le_pow_left₀ (by positivity) hdx _)) hd' hc ?_ ?_
  · rw [hQ',← he] at h₀
    rw [map_sub,map_mul,eval_C,map_sub,eval_C,mul_sub,sub_right_comm]
    simp only [map_add,map_mul,eval_C] at h₀
    rw [← sub_sub,sub_right_comm] at h₀
    exact h₀.trans (pow_le_pow_left₀ (by positivity) hdx _)
  dsimp only [coordHeight]
  omega

end SarnakK.PrimeTransfer.ArchPeriod
