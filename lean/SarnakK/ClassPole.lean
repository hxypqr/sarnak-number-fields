module

public import SarnakK.SmoothClass
public import SarnakK.TwistCoefficient
public import SarnakK.ZetaPole

/-!
# Which class twists can carry a main term?

Positive homogeneity on principal ideals rules out a nonzero norm
frequency. Thus a polar twist has all coefficients equal to one away
from the zero ideal. Representatives of all classes separate the twists.
The converse uses the residue of Dedekind zeta at one.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K}

/-- The prescribed finite and angular characters, on elements prime to b. -/
structure PrincipalData (χ : HeckeCharacter K) (b : ℕ) where
  pos : 0 < b
  residue : MulChar (labelRing K b) ℂ
  angular : mixedEmbedding.mixedSpace K → ℂ
  one : angular 1 = 1
  hom : ∀ r : ℝ, 0 < r → ∀ p : 𝓞 K, p ≠ 0 →
    angular (r • arch K p) = angular (arch K p)
  cont : ∀ x, mixedEmbedding.norm x ≠ 0 → ContinuousAt angular x
  value : ∀ x : 𝓞 K, x ≠ 0 → IsUnit (reduceLabel K b x) →
    coeff χ (Ideal.span {x}) = residue (reduceLabel K b x) * angular (arch K x)

def TrivialCoeffs (χ : HeckeCharacter K) : Prop :=
  ∀ J : Ideal (𝓞 K), J ≠ ⊥ → coeff χ J = 1

variable {b : ℕ}

theorem PrincipalData.pole (P : PrincipalData χ b) (L : ClassMap K)
    {ψ : ClassChar K} (D : Regularized (L.twist χ ψ)) (hc : NormAlternative K)
    {p : ℂ} (hp : D.pole = some p) :
    TrivialCoeffs (L.twist χ ψ) ∧ P.residue = 1 ∧
      ∀ x, mixedEmbedding.norm x ≠ 0 → P.angular x = 1 := by
  obtain ⟨t,ht⟩ := D.coeff_of_pole hc hp
  have h : OnPrincipal P.residue P.angular t := by
    intro x hx hu
    have hJ : Ideal.span ({x} : Set (𝓞 K)) ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    have hn : (Ideal.absNorm (Ideal.span {x}) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hJ)
    rw [← P.value x hx hu, ← L.twist_principal χ ψ x hx, ht _ hJ,
      Complex.cpow_def_of_ne_zero hn, ← Complex.natCast_log, Complex.ofReal_mul]
    congr 1
    ring
  obtain ⟨h0,hr⟩ := principal_pole P.pos P.residue P.angular P.one P.hom P.cont h
  refine ⟨?_,hr⟩
  intro J hJ
  rw [ht J hJ, h0, Complex.ofReal_zero, zero_mul, Complex.cpow_zero]

theorem ClassMap.unique_trivial (L : ClassMap K) {ψ τ : ClassChar K}
    (hψ : TrivialCoeffs (L.twist χ ψ)) (hτ : TrivialCoeffs (L.twist χ τ)) : ψ = τ := by
  apply DFunLike.ext
  intro x
  obtain ⟨J,hJ⟩ := ClassGroup.mk0_surjective x.toMul
  have hn : J.val ≠ ⊥ := nonZeroDivisors.ne_zero J.property
  have ha := (L.twist_coeff χ ψ J).symm.trans (hψ J.val hn)
  have hb := (L.twist_coeff χ τ J).symm.trans (hτ J.val hn)
  have hz : coeff χ J.val ≠ 0 := by
    intro he
    rw [he, zero_mul] at ha
    exact zero_ne_one ha
  rw [hJ] at ha hb
  exact mul_left_cancel₀ hz (ha.trans hb.symm)

def classMain (L : ClassMap K) (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K))
    (w : ℂ → ℂ) : ℂ :=
  if h : ∃ ψ : ClassChar K, TrivialCoeffs (L.twist χ ψ) then
    w 1 * (Classical.choose h) (-Additive.ofMul c) / (Fintype.card (ClassGroup (𝓞 K)) : ℂ)
  else 0

theorem PrincipalData.class_poles (P : PrincipalData χ b) (L : ClassMap K)
    (hc : NormAlternative K) (D : ∀ ψ : ClassChar K, Regularized (L.twist χ ψ))
    (c : ClassGroup (𝓞 K)) (w : ℂ → ℂ) :
    classMean c (fun ψ => poleMain (D ψ).pole w) = classMain L χ c w := by
  unfold classMain classMean
  split
  next h =>
    let ψ := Classical.choose h
    have ht : TrivialCoeffs (L.twist χ ψ) := Classical.choose_spec h
    have hp : (D ψ).pole = some 1 := (D ψ).trivial_pole ht
    rw [Finset.sum_eq_single ψ]
    · change poleMain (D ψ).pole w * ψ (-Additive.ofMul c) / _ = w 1 * ψ (-Additive.ofMul c) / _
      rw [hp, poleMain]
    · intro τ _ hne
      change poleMain (D τ).pole w * τ (-Additive.ofMul c) = 0
      cases he : (D τ).pole with
      | none => exact zero_mul (τ (-Additive.ofMul c))
      | some p => exact (hne (L.unique_trivial (P.pole L (D τ) hc he).1 ht)).elim
    · simp
  next hn =>
    have hnone (ψ : ClassChar K) : (D ψ).pole = none := by
      cases he : (D ψ).pole with
      | none => rfl
      | some p => exact (hn ⟨ψ,(P.pole L (D ψ) hc he).1⟩).elim
    simp [hnone, poleMain]

theorem PrincipalData.no_class_pole (P : PrincipalData χ b) (L : ClassMap K)
    (hne : ¬ (P.residue = 1 ∧ ∀ x, mixedEmbedding.norm x ≠ 0 → P.angular x = 1))
    (c : ClassGroup (𝓞 K)) (w : ℂ → ℂ) :
    classMain L χ c w = 0 := by
  unfold classMain
  split
  next h =>
    obtain ⟨ψ,hψ⟩ := h
    have ht : OnPrincipal P.residue P.angular 0 := by
      intro x hx hu
      have hJ : Ideal.span ({x} : Set (𝓞 K)) ≠ ⊥ := by
        rwa [Ne, Ideal.span_singleton_eq_bot]
      rw [← P.value x hx hu, ← L.twist_principal χ ψ x hx, hψ _ hJ,
        zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    exact (hne (principal_pole P.pos P.residue P.angular P.one P.hom P.cont ht).2).elim
  next => rfl

end SarnakK.Hecke
