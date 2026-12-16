module

public import SarnakK.CharBridgeEquation

/-! # From the functional equation to a uniform polynomial in the conductor -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K


def discrBase (K : Type) [Field K] [NumberField K] : ℝ :=
  max 1 (NumberField.discr K).natAbs

theorem one_le_discrBase : 1 ≤ discrBase K := le_max_left _ _

theorem discrBase_pos : 0 < discrBase K := zero_lt_one.trans_le one_le_discrBase

theorem NonNormEquation.polynomial (h : NonNormEquation K) {A : ℝ}
    (hA : 1 ≤ A) (ha : RightBound K A)
    {b : ℕ} (hb : 0 < b) {φ : V → ℂ} (hφ : Angular φ)
    {M : ℝ} (hm : 1 ≤ M) (hM : ArchHeight φ M)
    {χ : HeckeCharacter K} (hr : MatchesRay b φ χ) (D : Regularized χ)
    (hn : ∀ t : ℝ, ¬IdelicPower χ t)
    {z : ℂ} (hz : z.re ∈ Icc (7/8) (25/8)) :
    ‖D.F z‖ ≤ A * (discrBase K)^2 * 12^(2*dK) * (conductorBound K b M z)^2 := by
  obtain ⟨P,f,ε,L,hP,hf,hε,hQ,hd,hs,hg,he⟩ := h χ hn
  have hB := hP.bound hr hm hM
  have hf' : conductorScale f ≤ discrBase K * (b:ℝ)^dK :=
    mul_le_mul (le_max_right _ _) (hf.bound hb hφ hr) (Nat.cast_nonneg _) discrBase_pos.le
  let C := A * (discrBase K)^2 * 2^(2*dK) * ((b:ℝ)^dK)^2
  have hA' := zero_lt_one.trans_le hA
  have hC : A ≤ C := by
    have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
    exact ((le_mul_of_one_le_right hA'.le (one_le_pow₀ one_le_discrBase)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ hb')))
  have hC' := hA'.le.trans hC
  have h₀ (s : ℂ) (hw : s.re = -3/2 ∨ s.re = 4) :
      ‖L s‖ ≤ C * (3+M+|s.im|)^(2*dK) := by
    rcases hw with hw | hw
    · rw [he s (by linarith)]
      have hw' : 5/4 ≤ (1-s).re := by rw [Complex.sub_re,Complex.one_re,hw]; norm_num
      refine (P.left_edge hB hQ hε hw (ha χ⁻¹ _ hw')).trans ?_
      calc
        _ ≤ (2*(3+M+|s.im|))^(2*dK) * A * (discrBase K * (b:ℝ)^dK)^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ.le hf' 2) (by positivity)
        _ = _ := by unfold C; rw [mul_pow,mul_pow (discrBase K)]; ring
    · rw [← (hs s (by linarith)).tsum_eq]
      exact (ha χ s (by linarith)).trans
        (hC.trans (le_mul_of_one_le_right hC' (one_le_pow₀ (by linarith [abs_nonneg s.im]))))
  have hz' : z.re ∈ Icc (-3/2) 4 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  rw [D.eq_entire hd hs]
  refine (hg.polynomial hd hm hC' _ h₀ hz').trans_eq ?_
  have h12 : (12:ℝ)^(2*dK) = 2^(2*dK)*6^(2*dK) := by rw [← mul_pow]; norm_num
  unfold C conductorBound
  rw [h12,mul_pow ((b:ℝ)^dK),mul_comm 2 dK, pow_mul (3+M+|z.im|)]
  ring

end SarnakK.Hecke