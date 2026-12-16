module

public import SarnakK.SignBridgeRange
public import SarnakK.SignBridgePolynomial

/-!
# One pair of tolerances for all polynomial word lists

The net and mesh conditions below only depend on the degree of the
polynomial. The thresholds apply to all shorter lists, and to all
bands above the minimum number of labels.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField
open scoped Classical NumberField

def wordMesh (P : ℕ) : ℝ := (P:ℝ)⁻¹ / 2

theorem wordMesh_nonneg (P : ℕ) : 0 ≤ wordMesh P := by unfold wordMesh; positivity

def Concentrates (n : ℕ) (j ε : ℝ) : Prop :=
  j ≤ Real.exp (ε^2/8 * n) ∧ 2 ≤ ε * (ε^2/8 * n)

theorem Concentrates.mono {n m : ℕ} {i j ε : ℝ} (h : Concentrates n j ε)
    (hm : n ≤ m) (hi : i ≤ j) (he : 0 ≤ ε) : Concentrates m i ε := by
  have hh := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hm)
    (show 0 ≤ ε^2/8 by positivity)
  exact ⟨hi.trans (h.1.trans (Real.exp_le_exp.mpr hh)),h.2.trans
    (mul_le_mul_of_nonneg_left hh he)⟩

theorem RemovalRate.uniform {N J : ℕ → ℕ} {B η : ℕ → ℝ}
    (h : RemovalRate N J B η) {c δ : ℝ} (hc : 0 < c) (hd : 0 < δ) :
    ∀ᶠ P in atTop, ∃ a, 0 < a ∧ a ≤ 1 ∧ Concentrates (N P) (J P) a ∧
      c * B P * (4 * a + η P) ≤ δ := by
  filter_upwards [h.threshold (div_pos hd hc)] with P hP
  obtain ⟨a,ha,ha',h₁,h₂,h₃⟩ := hP
  refine ⟨a,ha,ha',⟨h₁,h₂⟩,?_⟩
  rw [mul_assoc]
  exact (le_div_iff₀' hc).mp h₃

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem concentration_thresholds {T : ℕ → Finset (𝓞 K)}
    (ht : MitsuiLower T id atTop) (r k : ℕ) {c C δ : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ P : ℕ in atTop,
    ∃ a b : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < b ∧ b ≤ 1 ∧
      Concentrates (T P).card ((P:ℝ)^(k+k)) a ∧
      Concentrates (bandIndex P^3) ((P:ℝ)^(k+k)) b ∧
      (5/4+c+1)*(auxiliaryCeiling dK r P + 1)^2*(4*a+2*wordMesh P) ≤ δ ∧
      2*(C+2*C+1)*(4*b+2*wordMesh P) ≤ δ := by
  let J := fun P : ℕ => P^(k+k)
  let B := fun P => (auxiliaryCeiling dK r P + 1)^2
  have hJ : ∀ᶠ P in atTop, 0 < J P ∧ (J P : ℝ) ≤ (P:ℝ)^(k+k) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with P hp
    exact ⟨pow_pos hp _,(Nat.cast_pow _ _).le⟩
  have hη (P : ℕ) : 2*wordMesh P = (P:ℝ)⁻¹ := mul_div_cancel₀ _ (by norm_num)
  have hs : Tendsto (fun P => 2*wordMesh P) atTop (𝓝 0) := by
    simp only [hη]
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hr := bandIndex_rate (hJ.mono fun _ h => h.2) hs
  have ht' : RemovalRate (fun P => (T P).card) J B (fun P => 2*wordMesh P) := by
    obtain ⟨c',hc',hm⟩ := ht
    refine RemovalRate.of_polynomial hc' tendsto_natCast_atTop_atTop ?_ ?_ hJ ?_
    · filter_upwards [hm,eventually_gt_atTop (0:ℕ)] with P hm' hp
      have hpow : (P:ℝ) ≤ (P:ℝ)^dK := by
        simpa only [pow_one] using pow_le_pow_right₀ (Nat.one_le_cast.mpr hp)
          (show 1 ≤ dK from Module.finrank_pos)
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc'.le)
        (Real.log_nonneg (Nat.one_le_cast.mpr hp))).trans hm'
    · filter_upwards [auxiliaryCeiling_subpower dK r 10] with P hp
      refine ⟨one_le_pow₀ (le_add_of_nonneg_left (zero_le_one.trans
        (auxiliaryCeiling_one _ _ _))),?_⟩
      unfold B
      rw [← pow_mul]
      exact hp
    filter_upwards [eventually_gt_atTop (0:ℕ)] with P hp
    rw [hη,inv_mul_cancel₀ (by positivity)]
    exact ⟨by positivity,le_rfl⟩
  filter_upwards [ht'.uniform (by positivity : 0 < 5/4+c+1) hδ,
    hr.uniform (by positivity : 0 < 2*(C+2*C+1)) hδ] with P htP hrP
  obtain ⟨a,ha,ha',hn,hm⟩ := htP
  obtain ⟨b,hb,hb',hn',hm'⟩ := hrP
  simp only [J,Nat.cast_pow,mul_one] at hn hn' hm'
  exact ⟨a,b,ha,ha',hb,hb',hn,hn',hm,hm'⟩

end SarnakK.OrdinaryLaw
