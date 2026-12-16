module

public import SarnakK.AnalyticKMellin

/-! # From theta transformations to the completed functional equation -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex NumberField Set Filter Topology MeasureTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def twistShift (ρ : Option ℝ) : ℂ := ((ρ.getD 0:ℝ):ℂ)*I

theorem twistShift_re (ρ : Option ℝ) : (twistShift ρ).re = 0 := by simp [twistShift]

/-- In the polar branch we regularize before evaluation. This specifies the
values at 0 and 1 without performing division at either pole. -/
def thetaNumerator (T : WeakFEPair ℂ) (ρ : Option ℝ) (s : ℂ) : ℂ :=
  match ρ with
  | none => T.Λ₀ s
  | some t =>
    (s-(1+(t:ℂ)*I)) * (s-(t:ℂ)*I) * T.Λ₀ (s-(t:ℂ)*I) -
    (s-(1+(t:ℂ)*I)) * T.f₀ + (s-(t:ℂ)*I) * (T.ε*T.g₀)

theorem thetaNumerator_entire (T : WeakFEPair ℂ) (ρ : Option ℝ) :
    Differentiable ℂ (thetaNumerator T ρ) := by
  cases ρ with
  | none => exact T.differentiable_Λ₀
  | some t =>
    have h := T.differentiable_Λ₀
    change Differentiable ℂ (fun s =>
      (s-(1+(t:ℂ)*I)) * (s-(t:ℂ)*I) * T.Λ₀ (s-(t:ℂ)*I) -
      (s-(1+(t:ℂ)*I)) * T.f₀ + (s-(t:ℂ)*I) * (T.ε*T.g₀))
    fun_prop

theorem thetaNumerator_strip (T : WeakFEPair ℂ) (ρ : Option ℝ) :
    QuadraticStrip (thetaNumerator T ρ) := by
  cases ρ with
  | none =>
    have h : QuadraticStrip T.Λ₀ := by
      simpa only [ofReal_zero,zero_mul,sub_zero] using theta_part_strip T 0
    exact h
  | some t =>
    have a := QuadraticStrip.shift (1+(t:ℂ)*I)
    have b := QuadraticStrip.shift ((t:ℂ)*I)
    exact (((a.mul b).mul (theta_part_strip T t)).sub
      (a.mul (QuadraticStrip.const T.f₀))).add (b.mul (QuadraticStrip.const (T.ε*T.g₀)))

theorem thetaNumerator_eq {T : WeakFEPair ℂ} {ρ : Option ℝ}
    (hk : T.k = 1) (h₀ : ρ = none → IsStrongFEPair T)
    {s : ℂ} (hs : s.re < 0 ∨ 1 < s.re) :
    thetaNumerator T ρ s = T.Λ (s - twistShift ρ) * completionPoles ρ s := by
  cases ρ with
  | none =>
    have h := h₀ rfl
    simp [thetaNumerator, twistShift, completionPoles, WeakFEPair.Λ, h.hf₀, h.hg₀]
  | some t =>
    have hr : (s-(t:ℂ)*I).re = s.re := by simp
    have ha : s-(t:ℂ)*I ≠ 0 := by
      intro he
      rw [he,zero_re] at hr
      rcases hs with h|h <;> linarith
    have hb : 1-(s-(t:ℂ)*I) ≠ 0 := by
      intro he
      rw [← sub_eq_zero.mp he,one_re] at hr
      rcases hs with h|h <;> linarith
    simp only [thetaNumerator, twistShift, completionPoles, WeakFEPair.Λ,
      Option.getD_some,hk,ofReal_one,smul_eq_mul]
    field_simp
    ring

/-- Real-variable input. With k = 1, the theta pair satisfies
f(1/x) = ε x g(x) for x > 0, with rapid decay after subtraction of
its two constant terms. Only the Mellin integrals in the half-plane of
absolute convergence are matched to ideal sums. -/
def HeckeTheta (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ χ : HeckeCharacter K,
    ∃ (P : InfinityType K) (f : Ideal (𝓞 K)) (ρ : Option ℝ) (T : WeakFEPair ℂ),
      P.Parameters χ ∧ ConductorIdeal χ f ∧ ‖T.ε‖ = 1 ∧ T.k = 1 ∧
      (∀ t, ρ = some t → IdelicPower χ t) ∧ (ρ = none → IsStrongFEPair T) ∧
      ∀ s : ℂ, 1 < s.re →
        mellin (fun x => T.f x - T.f₀) (s - twistShift ρ) =
          (conductorScale f : ℂ)^(s/2) * P.profile s * (∑' J, idealTerm χ s J) ∧
        mellin (fun x => T.g x - T.g₀) (s + twistShift ρ) =
          (conductorScale f : ℂ)^(s/2) * P.dual.profile s * (∑' J, idealTerm χ⁻¹ s J)

theorem HeckeTheta.completed (h : HeckeTheta K) : CompletedHecke K := by
  intro χ
  obtain ⟨P,f,ρ,T,hP,hf,hε,hk,hρ,h₀,he⟩ := h χ
  refine ⟨P,f,T.ε⁻¹,ρ,thetaNumerator T ρ,hP,hf,by rw [norm_inv,hε,inv_one],
    hρ,thetaNumerator_entire T ρ,thetaNumerator_strip T ρ,fun s hs => ?_⟩
  have hsplus : T.symm.k < (s + twistShift ρ).re := by
    rw [WeakFEPair.symm_k,hk,add_re,twistShift_re]
    linarith
  have hsminus : T.k < (s - twistShift ρ).re := by
    rw [hk,sub_re,twistShift_re]
    linarith
  constructor
  · rw [thetaNumerator_eq hk h₀ (.inr hs),← (T.hasMellin hsminus).2,
      (he s hs).1,completedSeries]
  have hl : (1-s).re < 0 := by rw [sub_re,one_re]; linarith
  have hshift : 1-s-twistShift ρ = (T.k:ℂ) - (s+twistShift ρ) := by
    rw [hk,ofReal_one]
    ring
  have hdual := (T.symm.hasMellin hsplus).2
  simp only [WeakFEPair.symm_f,WeakFEPair.symm_f₀] at hdual
  have hp := completionPoles_reflection ρ (1-s)
  rw [sub_sub_cancel] at hp
  rw [thetaNumerator_eq hk h₀ (.inl hl),hshift,T.functional_equation,← hdual,
    (he s hs).2,smul_eq_mul,completedSeries,hp]
  field_simp [T.hε]

end SarnakK.Hecke
