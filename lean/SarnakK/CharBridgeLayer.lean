module

public import SarnakK.RaisingBridgeMovingTest

/-! # Quantitative removal of smoothing at a finite exceptional layer -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem normalized_mass {ι : Type} (S : Finset ι) (f : ι → ℂ)
    {A M W V : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hW : 0 ≤ W) (hV : 0 < V)
    (hn : (S.card:ℝ) ≤ A*V) (hf : (∑ n ∈ S, ‖f n‖^2) ≤ M*W^2*V) :
    (∑ n ∈ S, ‖f n‖) / V ≤ Real.sqrt A * Real.sqrt M * W := by
  have he : (∑ n ∈ S, ‖f n‖) ≤ Real.sqrt (S.card:ℝ) * Real.sqrt (∑ n ∈ S, ‖f n‖^2) := by
    simpa using Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => 1) (fun n => ‖f n‖)
  rw [div_le_iff₀ hV]
  refine he.trans ((mul_le_mul (Real.sqrt_le_sqrt hn) (Real.sqrt_le_sqrt hf)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_mul hA,Real.sqrt_mul (by positivity : 0 ≤ M*W^2),Real.sqrt_mul hM,
    Real.sqrt_sq hW]
  calc
    _ = Real.sqrt A * Real.sqrt M * W * (Real.sqrt V)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hV.le]

def layerCost {ι : Type} (E : Finset ι) (C D ρ : ℝ) (x : ι) :=
  C*D*ρ + if x ∈ E then 2*C else 0

theorem layerCost_nonneg {ι : Type} {E : Finset ι} {C D ρ : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (n : ι) :
    0 ≤ layerCost E C D ρ n := by unfold layerCost; split <;> positivity

theorem MovingTest.layer {Z : 𝓞 K → ℂ} {L X H C D ρ : ℝ}
    (h : MovingTest Z L X H C D ρ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hρ : 0 ≤ ρ) :
    ∃ E : Finset (𝓞 K), (E.card:ℝ) ≤ C*(ρ+H⁻¹)*X^dK ∧
    ∀ x y, ‖arch K y - arch K x‖ ≤ ρ*H → ‖Z y - Z x‖ ≤ layerCost E C D ρ x := by
  obtain ⟨E,hE,he⟩ := h.osc
  refine ⟨E,hE,fun x y hy => ?_⟩
  by_cases hx : x ∈ E
  · rw [layerCost,ite_eq_left hx]
    exact (norm_sub_le _ _).trans ((add_le_add (h.unit y) (h.unit x)).trans
      (by linarith [show 0 ≤ C*D*ρ by positivity]))
  rw [layerCost,ite_eq_right hx,add_zero]
  exact he x hx y hy

set_option maxHeartbeats 1200000 in
theorem layerCost_bound {ι : Type} (S E : Finset ι) (f : ι → ℂ)
    {A M W V C D ρ H : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hW : 0 ≤ W) (hV : 0 < V)
    (hC : 1 ≤ C) (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hH : 0 ≤ H)
    (hn : (S.card:ℝ) ≤ A*V) (hE : (E.card:ℝ) ≤ C*(ρ+H⁻¹)*V)
    (hf : (∑ n ∈ S, ‖f n‖^2) ≤ M*W^2*V) :
    (∑ n ∈ S, ‖f n‖ * layerCost E C D ρ n) / V ≤
      (Real.sqrt A + 2)*Real.sqrt M*C^2*(D*ρ + Real.sqrt (ρ+H⁻¹))*W := by
  have hc := zero_le_one.trans hC
  let S' := S.filter (fun x => x ∈ E)
  have hn' : (S'.card:ℝ) ≤ C*(ρ+H⁻¹)*V :=
    (Nat.cast_le.mpr (Finset.card_le_card (fun _ h => (Finset.mem_filter.mp h).2))).trans hE
  have hf' : (∑ n ∈ S', ‖f n‖^2) ≤ M*W^2*V := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
      (fun _ _ _ => sq_nonneg _)).trans hf
  have h := normalized_mass S f hA hM hW hV hn hf
  have h' := normalized_mass S' f (by positivity) hM hW hV hn' hf'
  have he : (∑ n ∈ S, ‖f n‖ * layerCost E C D ρ n) / V =
      C*D*ρ*((∑ n ∈ S, ‖f n‖)/V) + 2*C*((∑ n ∈ S', ‖f n‖)/V) := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,Finset.mul_sum,Finset.mul_sum]
    unfold S'
    rw [Finset.sum_filter,← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun n _ => by unfold layerCost; split <;> ring
  rw [he]
  refine (add_le_add (mul_le_mul_of_nonneg_left h (by positivity))
    (mul_le_mul_of_nonneg_left h' (by positivity))).trans ?_
  rw [Real.sqrt_mul hc]
  have hs : Real.sqrt C ≤ C := Real.sqrt_le_iff.mpr ⟨hc,le_self_pow₀ hC (by decide)⟩
  calc
    _ ≤ C^2*D*ρ*(Real.sqrt A*Real.sqrt M*W) +
        2*C*(C*Real.sqrt (ρ+H⁻¹)*Real.sqrt M*W) := by
      gcongr
      exact le_self_pow₀ hC (by decide)
    _ ≤ _ := by
      have h₁ : 0 ≤ 2*C^2*D*ρ*Real.sqrt M*W := by positivity
      have h₂ : 0 ≤ C^2*Real.sqrt A*Real.sqrt M*Real.sqrt (ρ+H⁻¹)*W := by positivity
      linarith only [h₁,h₂]

end SarnakK.PrimeTransfer
