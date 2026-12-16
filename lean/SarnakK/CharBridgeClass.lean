module

public import SarnakK.CharBridgeShift
public import SarnakK.CharBridgeModulus
public import SarnakK.SmoothClass
public import SarnakK.TwistCoefficient
public import SarnakK.IdeleClassMap

/-! # Liouville cancellation in a fixed ideal class away from a modulus -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain Set
open scoped Classical ContDiff nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : Ideal (𝓞 K)}

def classOfIdeal (J : Ideal (𝓞 K)) : ClassGroup (𝓞 K) :=
  if h : J = ⊥ then 1 else ClassGroup.mk0 ⟨J,mem_nonZeroDivisors_of_ne_zero h⟩

def signedClass (q : Ideal (𝓞 K)) (c : ClassGroup (𝓞 K)) (χ : HeckeCharacter K)
    (f : ℝ → ℂ) (X : ℝ) (J : Ideal (𝓞 K)) :=
  if classOfIdeal J = c ∧ IsCoprime J q then smoothSigned χ f X J else 0

theorem ClassMap.signed_sum (L : ClassMap K) (hq : q ≠ ⊥)
    (c : ClassGroup (𝓞 K)) (χ : HeckeCharacter K) (f : ℝ → ℂ) (X : ℝ)
    (hs : ∀ ψ : ClassChar K,
      Summable (sift (ramifiedSet hq) (smoothSigned (L.twist χ ψ) f X))) :
    HasSum (signedClass q c χ f X)
      (classMean c (fun ψ => ∑' J, sift (ramifiedSet hq) (smoothSigned (L.twist χ ψ) f X) J)) := by
  let S := ramifiedSet hq
  have h (ψ : ClassChar K) (J : Ideal (𝓞 K)) :
      sift S (smoothSigned (L.twist χ ψ) f X) J =
        sift S (smoothSigned χ f X) J * ψ (Additive.ofMul (classOfIdeal J)) := by
    by_cases hj : J = ⊥
    · simp [hj,sift,smoothSigned,coeff]
    have ht := L.twist_coeff χ ψ ⟨J,mem_nonZeroDivisors_of_ne_zero hj⟩
    simp only [sift,smoothSigned,classOfIdeal,dite_eq_right hj,ht]
    split <;> ring
  refine (classMean_hasSum c classOfIdeal (sift S (smoothSigned χ f X))
    (fun ψ => sift S (smoothSigned (L.twist χ ψ) f X)) _ h
    (fun ψ => (hs ψ).hasSum)).congr_fun ?_
  intro J
  simp only [signedClass,sift,S,ramifiedSet_iff hq]
  by_cases hx : classOfIdeal J = c <;> simp [hx]

theorem ClassMap.signed_class_bound (L : ClassMap K) (H : Hypothesis K) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ χ : HeckeCharacter K,
      ∃ D : ∀ ψ : ClassChar K, Regularized (L.twist χ ψ),
      ∀ {B T C : ℝ}, 1 ≤ B → 1 ≤ T → 0 ≤ C →
      (∀ ψ, DiskGrowth (D ψ) B T C) →
      ∀ q : Ideal (𝓞 K), q ≠ ⊥ → ∀ {X r R : ℝ}, 0 < X → 0 < r →
      ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → (∀ x, f x ≠ 0 → x ∈ Icc r R) →
      ∀ c : ClassGroup (𝓞 K), Summable (signedClass q c χ f X) ∧
        ‖∑' J, signedClass q c χ f X J‖ ≤
          ((Ideal.absNorm q : ℝ) * squareMajorant K * inverseCost U * (B * T)^inverseDegree C) *
          highMellinCost (inverseDegree C) f * X ^ (15/16 : ℝ) / 2 := by
  obtain ⟨U,hU,hu⟩ := center_log_lower H
  refine ⟨U,hU,?_⟩
  intro χ
  let D := fun ψ : ClassChar K => (regularize H (L.twist χ ψ)).some
  refine ⟨D,?_⟩
  intro B T C hB hT hC hg q hq X r R hX hr f hf hs c
  have h := fun ψ => (hg ψ).smooth_signed H hB hT hC hU (hu _ (D ψ)) (ramifiedSet hq)
    hX hr hf hs
  have hh := L.signed_sum hq c χ f X (fun ψ => (h ψ).1)
  refine ⟨hh.summable,?_⟩
  rw [hh.tsum_eq]
  have h' := classMean_error c (fun ψ => ∑' J, sift (ramifiedSet hq)
    (smoothSigned (L.twist χ ψ) f X) J) (fun _ => 0)
    (fun ψ => by rw [sub_zero]; exact (h ψ).2)
  have he : classMean c (fun _ => 0) = 0 := by simp [classMean]
  rw [he,sub_zero] at h'
  have hi := inverseCost_pos U
  have hm := squareMajorant_nonneg K
  have hw := highMellinCost_nonneg (inverseDegree C) f
  have hb : 0 < B := by linarith
  have ht : 0 < T := by linarith
  refine h'.trans ?_
  gcongr
  exact ramifiedSet_cost hq

end SarnakK.Hecke
