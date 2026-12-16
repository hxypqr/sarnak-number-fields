module

public import SarnakK.PlaneKRound

/-!
# Height of the common character obtained by rounding a log row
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

variable {M X : ℝ} {U W : Fin (Module.finrank ℚ K) → ℝ}
    {γ : (mixedEmbedding.mixedSpace K)ˣ →ₜ* Circle}

theorem row_height (hm : 0 ≤ M) (hw : ∀ j, |W j| ≤ M) (hu : ∀ j, |W j-U j| ≤ 1)
    (hc : ∀ x : Vˣ, γ x = Circle.exp (∑ j, U j * logCoord x j)) (x : Vˣ) :
    ‖(γ x:ℂ)-1‖ ≤ (4 + 2*(dK:ℝ)*(M+1))*‖x.val-1‖ := by
  by_cases hx : ‖x.val-1‖ ≤ 1/2
  · have hb (j) : |U j| ≤ M+1 := by
      rw [show U j = W j - (W j - U j) by ring]
      exact (abs_sub _ _).trans (add_le_add (hw _) (hu _))
    have h := chart_wave_diff (K:=K) (by positivity : 0 ≤ M+1) hb hx (show ‖(1:Vˣ).val-1‖ ≤ 1/2 by simp)
    rw [← hc,← hc,map_one,Circle.coe_one,Units.val_one] at h
    exact h.trans (by nlinarith [norm_nonneg (x.val-1)])
  have hf := norm_sub_le (γ x:ℂ) 1
  rw [Circle.norm_coe,norm_one] at hf
  refine hf.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (show 4 ≤ 4 + 2*(dK:ℝ)*(M+1) from le_add_of_nonneg_right (by positivity))
    (norm_nonneg (x.val-1))))
  linarith

theorem height_common {R : ℕ} (hm : 0 ≤ M) (hw : ∀ j, |W j| ≤ M) (hu : ∀ j, |W j-U j| ≤ 1)
    (hc : ∀ x : Vˣ, γ x = Circle.exp (∑ j, U j * logCoord x j))
    (hX : 8*(4+2*(dK:ℝ)*(M+1)) ≤ X^R) :
    ∃ α : 𝓞 K → ℂ, CommonPhase α X R ∧
      ∀ n : 𝓞 K, n ≠ 0 → α n = (γ (embedUnit n):ℂ) := by
  let A := 4 + 2*(dK:ℝ)*(M+1)
  have ha : 1 ≤ A := by
    unfold A
    exact (by norm_num : (1:ℝ) ≤ 4).trans (le_add_of_nonneg_right (by positivity))
  have ha' := zero_lt_one.trans_le ha
  have hn : NearChar γ A⁻¹ 1 := by
    intro x hx
    refine (row_height hm hw hu hc x).trans ?_
    exact (mul_le_mul_of_nonneg_left hx.le ha'.le).trans_eq (mul_inv_cancel₀ ha'.ne')
  obtain ⟨t,ht,he⟩ := near_polar hn (by positivity) (inv_le_one_of_one_le₀ ha) le_rfl
  rw [div_inv_eq_mul] at ht
  refine ⟨archPhase (angularPart γ) t,⟨angularPart γ,t,?_,ht.trans hX,rfl⟩,?_⟩
  · intro y
    exact (row_height hm hw hu hc y.val).trans (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left ha'.le (by norm_num : (1:ℝ) ≤ 8)).trans hX) (norm_nonneg _))
  intro n hn'
  exact (polarChar_eval (angularPart γ) t hn').symm.trans
    (congrArg (fun χ : Vˣ →ₜ* Circle => (χ (embedUnit n):ℂ)) he.symm)

end SarnakK.PrimeTransfer.ArchPeriod
