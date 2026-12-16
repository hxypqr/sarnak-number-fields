module

public import SarnakK.CharBridgePoleCost

/-! # A majorant retaining both the norm ordinate and the angular height -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

set_option maxHeartbeats 800000 in
theorem normMode_main {b : ℕ} (hb : 0 < b) (η : MulChar (labelRing K b) ℂ)
    (t : ℝ) (φ : V → ℂ) (ha : Angular φ)
    (hh : ∀ r : ℝ, 0 < r → ∀ x : 𝓞 K, x ≠ 0 → φ (r • arch K x) = φ (arch K x))
    {χ : HeckeCharacter K} (hc : NormAlternative K)
    (he : ∀ x : 𝓞 K, x ≠ 0 → IsUnit (reduceLabel K b x) →
      coeff χ (Ideal.span {x}) = η (reduceLabel K b x) * normMode t φ (arch K x))
    (F : ClassMap K) (D : ∀ ψ : ClassChar K, Regularized (F.twist χ ψ))
    {X L r R y : ℝ} {d : ℕ} (hX : 0 < X) (hr : 0 < r)
    (hL : 0 ≤ L) (hy : 1 ≤ y)
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hs : ∀ x, f x ≠ 0 → x ∈ Icc r R)
    (hm : mellinCost f ≤ L / y^(d+5)) :
    let z := classMean 1 (fun ψ => poleMain (D ψ).pole (scaleWeight X (mellin f)))
    (z ≠ 0 → η = 1 ∧ ∀ x, mixedEmbedding.norm x ≠ 0 → φ x = 1) ∧
    ‖z‖ ≤ X * (L / y^(d+5)) / (1+t^2)^2 := by
  refine ⟨?_,?_⟩
  · intro hz
    by_cases h : ∃ ψ p, (D ψ).pole = some p
    · obtain ⟨ψ,p,hp⟩ := h
      exact (normMode_pole hb η t φ ha hh hc he F (D ψ) hp).2
    have hn (ψ : ClassChar K) : (D ψ).pole = none := by
      cases hψ : (D ψ).pole with
      | none => rfl
      | some p => exact (h ⟨ψ,p,hψ⟩).elim
    exact (hz (by simp [classMean,hn,poleMain])).elim
  have hy' : 0 < y := by linarith
  have hz : classMean (1 : ClassGroup (𝓞 K)) (fun _ => 0) = 0 := by simp [classMean]
  rw [← sub_zero (classMean 1 _),← hz]
  apply classMean_error
  intro ψ
  rw [sub_zero]
  cases hp : (D ψ).pole with
  | none => rw [poleMain,norm_zero]; positivity
  | some p =>
    obtain ⟨rfl,_,hφ⟩ := normMode_pole hb η t φ ha hh hc he F (D ψ) hp
    have hz' : (1 + (t:ℂ) * Complex.I).re ∈ Icc sigma₀ 2 := by
      norm_num [sigma₀,Set.mem_Icc]
    have h := (mellin_fourth hr hf hs _ hz').trans hm
    simp only [Complex.add_im,Complex.one_im,Complex.mul_I_im,Complex.ofReal_re,zero_add] at h
    rw [poleMain,scaleWeight,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hX,
      show (1 + (t:ℂ) * Complex.I).re = 1 by simp, Real.rpow_one]
    rw [le_div_iff₀ (by positivity : 0 < (1+t^2)^2),mul_assoc]
    exact mul_le_mul_of_nonneg_left h hX.le

end SarnakK.Hecke