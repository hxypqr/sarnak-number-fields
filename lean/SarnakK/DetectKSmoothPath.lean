module

public import SarnakK.DetectKFlowRational

/-! # Coordinate smoothness, products and conversion to relative steps -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}


structure Smooth (X : PolynomialSpace e) (L B : ℕ) (g : 𝓞 K → X.G) : Prop where
  norm : ∀ t, PositiveBox e L t → ‖X.coord (g t)‖ ≤ B
  lip : ∀ t, PositiveBox e L t → ∀ u, PositiveBox e L u →
    ‖X.coord (g t)-X.coord (g u)‖ ≤ B*(‖rawTime e t-rawTime e u‖/L)

theorem Smooth.mono (h : Smooth X L B g) (hb : B ≤ P) : Smooth X L P g :=
  ⟨fun t ht => (h.norm t ht).trans (Nat.cast_le.mpr hb),
    fun t ht u hu => (h.lip t ht u hu).trans (by gcongr)⟩

theorem Smooth.one (X : PolynomialSpace e) (hz : X.coord 1 = 0) (L B : ℕ) :
    Smooth X L B 1 := by
  constructor
  · simp [hz]
  intro t _ u _
  simp only [Pi.one_apply,sub_self,norm_zero]
  positivity

theorem Smooth.product (h : Control A B) {u v : 𝓞 K → X.G}
    (hu : Smooth X L B u) (hv : Smooth X L B v) :
    Smooth X L (B^(1+s+1)) (u*v) := by
  have he : (lawCost (Fintype.card X.I) s M:ℝ) * B^s ≤ (B:ℝ)^(1+s) := by
    rw [pow_add,pow_one]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.law) (by positivity)
  constructor
  · intro t ht
    refine (A.law.product le_rfl h.one (hu.norm _ ht) (hv.norm _ ht)).trans ?_
    rw [Nat.cast_pow]
    exact he.trans (pow_le_pow_right₀ h.one (Nat.le_succ _))
  intro t ht a ha
  refine (A.law.product_lip le_rfl h.one (hu.norm _ ht) (hv.norm _ ht)
    (hu.norm _ ha) (hv.norm _ ha) (hu.lip _ ht _ ha) (hv.lip _ ht _ ha)).trans ?_
  rw [Nat.cast_pow,pow_succ (B:ℝ) (1+s),mul_assoc ((B:ℝ)^(1+s))]
  exact mul_le_mul_of_nonneg_right he (by positivity)

def terminalCost (s : ℕ) := 1+(1+s)*s+1

theorem Smooth.steps (h : Control A B) (hg : Smooth X L B g) :
    X.smoothSteps L (B^terminalCost s) g := by
  intro t ht i hi
  have hn := hg.norm t ht
  have hv := hg.norm _ hi
  have hp : (B:ℝ) ≤ (B:ℝ)^(1+s) := le_self_pow₀ h.one (by omega)
  have hr : (1:ℝ) ≤ (B:ℝ)^(1+s) := h.one.trans hp
  have hx : ‖X.coord ((g t)⁻¹)‖ ≤ (B:ℝ)^(1+s) := by
    refine (A.law.inverse le_rfl h.one hn).trans ?_
    rw [pow_add,pow_one]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.law) (by positivity)
  have hu : ‖X.coord (g (t+timeBasis e i))-X.coord (g t)‖ ≤ (B:ℝ)/L := by
    refine (hg.lip _ hi _ ht).trans ?_
    rw [map_add,add_sub_cancel_left,← mul_div_assoc]
    have h' := CentralData.raw_unit e i
    rw [Nat.cast_one] at h'
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) h') (by positivity)
  have hw := A.law.product_lip le_rfl hr (hv.trans hp) hx (hn.trans hp) hx hu
    (by rw [sub_self,norm_zero]; positivity)
  rw [mul_inv_cancel,A.law.zero,sub_zero] at hw
  refine hw.trans ?_
  rw [← mul_div_assoc,terminalCost,Nat.cast_pow,pow_succ,pow_add (B:ℝ) 1 ((1+s)*s),pow_one,pow_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.law)
      (by positivity)) (by positivity)) (by positivity)

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
