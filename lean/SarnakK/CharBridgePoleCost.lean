module

public import SarnakK.CharBridgePoleMode
public import SarnakK.MellinDecay

/-! # Two powers of saving from a large angular or norm frequency -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

private theorem pole_denom {t L X P D y a : ℝ} {d : ℕ}
    (hX : 0 < X) (ha : 0 ≤ a) (hP : 0 < P) (hy : 1 ≤ y)
    (hD : P ≤ D * (1 + t^2) * y)
    (hL : a * (1 + t^2)^2 ≤ L / y^(d+5)) :
    X * a ≤ (X * L * D^2 / P^2) / y^(d+2) := by
  have hy' : 0 < y := by linarith
  have hL' := (le_div_iff₀ (by positivity : 0 < y^(d+5))).mp hL
  rw [le_div_iff₀ (by positivity : 0 < y^(d+2)),le_div_iff₀ (by positivity : 0 < P^2)]
  calc
    _ ≤ X * a * y^(d+2) * (D * (1 + t^2) * y)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP.le hD 2) (by positivity)
    _ = X * (a * (1 + t^2)^2 * y^(d+4)) * D^2 := by ring
    _ ≤ X * L * D^2 := by
      gcongr
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hy (by omega : d+4 ≤ d+5)) (by positivity)).trans hL'

set_option maxHeartbeats 800000 in
theorem normMode_pole_bound {b : ℕ} (hb : 0 < b) (η : MulChar (labelRing K b) ℂ)
    (t : ℝ) (φ : V → ℂ) (ha : Angular φ)
    (hh : ∀ r : ℝ, 0 < r → ∀ x : 𝓞 K, x ≠ 0 → φ (r • arch K x) = φ (arch K x))
    {χ : HeckeCharacter K} (hc : NormAlternative K)
    (he : ∀ x : 𝓞 K, x ≠ 0 → IsUnit (reduceLabel K b x) →
      coeff χ (Ideal.span {x}) = η (reduceLabel K b x) * normMode t φ (arch K x))
    (F : ClassMap K) (D : ∀ ψ : ClassChar K, Regularized (F.twist χ ψ))
    {X L P A r R y : ℝ} {d : ℕ} (hX : 0 < X) (hP : 0 < P) (hr : 0 < r)
    (hL : 0 ≤ L) (hy : 1 ≤ y)
    (hhigh : (∀ x, mixedEmbedding.norm x ≠ 0 → φ x = 1) → P ≤ A * (1 + t^2) * y)
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hs : ∀ x, f x ≠ 0 → x ∈ Icc r R)
    (hm : mellinCost f ≤ L / y^(d+5)) :
    ‖classMean 1 (fun ψ => poleMain (D ψ).pole (scaleWeight X (mellin f)))‖ ≤
      (X * L * A^2 / P^2) / y^(d+2) := by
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
    exact pole_denom hX (norm_nonneg _) hP hy (hhigh hφ) h

end SarnakK.Hecke