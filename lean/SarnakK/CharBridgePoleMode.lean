module

public import SarnakK.CharBridgeShiftPole
public import SarnakK.CharBridgeNormMode

/-! # Identifying the exceptional Mellin ordinate of a polar character -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

theorem normMode_pole {b : ℕ} (hb : 0 < b) (η : MulChar (labelRing K b) ℂ)
    (t : ℝ) (φ : V → ℂ) (ha : Angular φ)
    (hh : ∀ r : ℝ, 0 < r → ∀ x : 𝓞 K, x ≠ 0 → φ (r • arch K x) = φ (arch K x))
    {χ : HeckeCharacter K} (hc : NormAlternative K)
    (he : ∀ x : 𝓞 K, x ≠ 0 → IsUnit (reduceLabel K b x) →
      coeff χ (Ideal.span {x}) = η (reduceLabel K b x) * normMode t φ (arch K x))
    (L : ClassMap K) {ψ : ClassChar K} (D : Regularized (L.twist χ ψ))
    {p : ℂ} (hp : D.pole = some p) :
    p = 1 + (t:ℂ) * Complex.I ∧ η = 1 ∧ ∀ x, mixedEmbedding.norm x ≠ 0 → φ x = 1 := by
  obtain ⟨v,hv⟩ := D.coeff_of_pole hc hp
  have hh' : OnPrincipal η φ (v - t) := by
    intro x hx hu
    have hJ : Ideal.span ({x} : Set (𝓞 K)) ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    have hn : (Ideal.absNorm (Ideal.span {x}) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hJ)
    have hhx := he x hx hu
    rw [← L.twist_principal χ ψ x hx,hv _ hJ,normMode,norm_arch,normOsc,
      Complex.ofReal_natCast,← mul_assoc] at hhx
    apply mul_right_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hn) :
      (Ideal.absNorm (Ideal.span {x}) : ℂ) ^ ((t:ℂ) * Complex.I) ≠ 0)
    rw [← hhx,Complex.cpow_def_of_ne_zero hn,Complex.cpow_def_of_ne_zero hn,
      ← Complex.exp_add,← Complex.natCast_log,Complex.ofReal_mul,Complex.ofReal_sub]
    congr 1
    ring
  obtain ⟨h0,hη,hφ⟩ := principal_pole hb η φ ha.one hh ha.cont hh'
  obtain rfl := sub_eq_zero.mp h0
  exact ⟨Option.some.inj (hp.symm.trans (D.norm_pole v hv)),hη,hφ⟩

end SarnakK.Hecke