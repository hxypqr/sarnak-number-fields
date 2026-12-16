module

public import SarnakK.TimedResidue

/-!
# Sampling a prescribed residue by shifting a stationary point

The same starting point may be used for every requested residue.
Averaging that list is just averaging over the shifts by a fixed
transversal, in a point-dependent order. In particular a measurable
choice of independent conditional points is unnecessary.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open MeasureTheory Filter
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable (e : Coordinates K) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)

def pin (y : Y) (z : (𝓞 K ⧸ I)) : Y :=
  timedShift e (Quotient.out (z - readIdeal e I hI y.2)) y

theorem pin_time (y : Y) (z : (𝓞 K ⧸ I)) : (pin e I hI y z).1 = y.1 := rfl

theorem pin_residue (y : Y) (z : (𝓞 K ⧸ I)) : readIdeal e I hI (pin e I hI y z).2 = z := by
  let a := z - readIdeal e I hI y.2
  have he : Ideal.Quotient.mk I (Quotient.out a) = a := Quotient.out_eq a
  change readIdeal e I hI (shiftState e (Quotient.out a) y.2) = z
  rw [readIdeal_shiftState,he]
  unfold a
  abel

variable [Fintype (𝓞 K ⧸ I)] {μ : Measure (TimedOrbit K)}

theorem pin_ae (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    {P : Y → Prop} (hp : ∀ᵐ y ∂μ, P y) :
    ∀ᵐ y ∂μ, ∀ z : (𝓞 K ⧸ I), P (pin e I hI y z) := by
  have hh (a : (𝓞 K ⧸ I)) : ∀ᵐ y ∂μ, P (timedShift e (Quotient.out a) y) :=
    (hs (Quotient.out a)).quasiMeasurePreserving.ae hp
  filter_upwards [ae_all_iff.mpr hh] with y hy z
  exact hy (z - readIdeal e I hI y.2)

theorem pin_average (g : Y → ℝ) (y : Y) :
    (𝔼 z : (𝓞 K ⧸ I), g (pin e I hI y z)) =
      𝔼 a : (𝓞 K ⧸ I), g (timedShift e (Quotient.out a) y) := by
  apply Fintype.expect_equiv (Equiv.addRight (-(readIdeal e I hI y.2)))
  intro z
  unfold pin
  rw [sub_eq_add_neg]
  rfl

theorem pin_integrable (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    (g : Y → ℝ) (hg : Integrable g μ) :
    Integrable (fun y => 𝔼 z : (𝓞 K ⧸ I), g (pin e I hI y z)) μ := by
  simp_rw [pin_average,Fintype.expect_eq_sum_div_card]
  have hi (a : (𝓞 K ⧸ I)) : Integrable (fun y => g (timedShift e (Quotient.out a) y)) μ :=
    (hs (Quotient.out a)).integrable_comp_of_integrable hg
  exact (integrable_finsetSum _ fun a _ => hi a).div_const _

theorem pin_integral (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    (g : Y → ℝ) (hg : Integrable g μ) :
    (∫ y, 𝔼 z : (𝓞 K ⧸ I), g (pin e I hI y z) ∂μ) = ∫ y, g y ∂μ := by
  let f (a : (𝓞 K ⧸ I)) (y : Y) := g (timedShift e (Quotient.out a) y)
  have hf (a) : Integrable (f a) μ := (hs (Quotient.out a)).integrable_comp_of_integrable hg
  have h (a) : (∫ y, f a y ∂μ) = ∫ y, g y ∂μ := by
    have ht := hs (Quotient.out a)
    have ha : AEStronglyMeasurable g (μ.map (timedShift e (Quotient.out a))) :=
      ht.map_eq.symm ▸ hg.aestronglyMeasurable
    have he := integral_map ht.measurable.aemeasurable ha
    rw [ht.map_eq] at he
    exact he.symm
  calc
    _ = ∫ y, 𝔼 a : (𝓞 K ⧸ I), f a y ∂μ := by simp_rw [pin_average]; rfl
    _ = 𝔼 a : (𝓞 K ⧸ I), ∫ y, f a y ∂μ := by
      simp only [Fintype.expect_eq_sum_div_card]
      rw [integral_div,integral_finsetSum _ (f := f) (fun a _ => hf a)]
    _ = _ := by simp_rw [h,Fintype.expect_const]

end SarnakK.OrdinaryLaw
