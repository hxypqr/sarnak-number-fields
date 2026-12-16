module

public import SarnakK.LawEntropyInverse
public import SarnakK.LawEntropyPeriod
public import SarnakK.PrefixBridgeResidue

/-!
# The previous word at a single hit site

A row sends one old word. Its translation depends on the state, but
on a hit at a given site it must be the representative of that site's
class. The change of variables can therefore be made separately at
each site without conditioning on all the other residues.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {a : 𝓞 K} {P : Ideal (𝓞 K)}

def messageState (e : Coordinates K) (ha : a ≠ 0) (hP : P ≠ ⊥)
    (rep : (𝓞 K ⧸ P) → 𝓞 K) (y : Y) : Y :=
  rowPull e ha (rep (-readIdeal e P hP y.2)) y

theorem measurable_messageState (e : Coordinates K) (ha : a ≠ 0) (hP : P ≠ ⊥)
    [Fintype (𝓞 K ⧸ P)] (rep : (𝓞 K ⧸ P) → 𝓞 K) :
    Measurable (messageState e ha hP rep) := by
  intro s hs
  have he : messageState e ha hP rep ⁻¹' s =
      ⋃ b, {y : Y | readIdeal e P hP y.2 = b} ∩ (rowPull e ha (rep (-b)) ⁻¹' s) := by
    ext y
    simp [messageState]
  rw [he]
  exact MeasurableSet.iUnion fun b =>
    (ideal_atom_measurable e P hP b).inter (measurable_rowPull e ha _ hs)

theorem residue_row_push (e : Coordinates K) {T : Ideal (𝓞 K)} (hT : T ≠ ⊥)
    (a b x i : 𝓞 K) (hx : x = b + a * i) (z : Y) :
    readIdeal e T hT (rowPush e a b z).2 + Ideal.Quotient.mk T x =
      Ideal.Quotient.mk T a * (readIdeal e T hT z.2 + Ideal.Quotient.mk T i) := by
  change readIdeal e T hT (shiftState e (-b) (dilateState e a z.2)) + _ = _
  rw [readIdeal_shiftState,readIdeal_dilateState,map_neg,hx,map_add,map_mul]
  ring

theorem row_representative (e : Coordinates K) (ha : a ≠ 0) (hP : P ≠ ⊥)
    (hgen : Ideal.span {a} = P) (rep : (𝓞 K ⧸ P) → 𝓞 K)
    (hr : ∀ b, Ideal.Quotient.mk P (rep b) = b) (x : 𝓞 K) (y : Y) (F : 𝓞 K → ℝ) :
    (if readIdeal e P hP y.2 + Ideal.Quotient.mk P x = 0 then
        (Ideal.absNorm P : ℝ) else 0) * F (rep (-readIdeal e P hP y.2)) =
      Ideal.absNorm P * (markBase e a (timedData K
        (timedShift e (rep (Ideal.Quotient.mk P x)) y)) * F (rep (Ideal.Quotient.mk P x))) := by
  subst P
  rw [markBase_timedData e a ha,dividesState]
  simp only [timedShift,readIdeal_shiftState,hr]
  by_cases h : readIdeal e (Ideal.span {a}) hP y.2 + Ideal.Quotient.mk (Ideal.span {a}) x = 0
  · have he : -readIdeal e (Ideal.span {a}) hP y.2 = Ideal.Quotient.mk (Ideal.span {a}) x :=
      neg_eq_iff_add_eq_zero.mpr h
    rw [ite_eq_left h,ite_eq_left h,he,one_mul]
  rw [ite_eq_right h,ite_eq_right h]
  ring

variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {μ ν : Measure (TimedOrbit K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

set_option maxHeartbeats 2000000 in
theorem TimedSamples.single_row_error (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop) (ha : a ≠ 0)
    (hν : TimedSamples e ((timeMul e a) ⁻¹' Ω) R (U : Filter ℕ) ν)
    (hP : P ≠ ⊥) (hgen : Ideal.span {a} = P)
    (rep : (𝓞 K ⧸ P) → 𝓞 K) (hr : ∀ b, Ideal.Quotient.mk P (rep b) = b)
    {T : Ideal (𝓞 K)} (hT : T ≠ ⊥) (hTP : T ≤ P) (W : (𝓞 K ⧸ T) → ℝ)
    (hu : ∀ r, W (Ideal.Quotient.mk T a * r) = W r)
    (x i : 𝓞 K) (hx : x = rep (Ideal.Quotient.mk P x) + a * i)
    (g : Y → ℝ) (hg : Measurable g) :
    (∫ y, (if Ideal.Quotient.factor hTP (readIdeal e T hT y.2 + Ideal.Quotient.mk T x) = 0
        then (Ideal.absNorm P : ℝ) else 0) *
      W (readIdeal e T hT y.2 + Ideal.Quotient.mk T x) *
      (prediction μ (x : K) y - weight .liouville a * g (messageState e ha hP rep y))^2 ∂μ) =
    Ideal.absNorm P * (∫ z, W (readIdeal e T hT z.2 + Ideal.Quotient.mk T i) *
      (prediction ν (i : K) z - g z)^2 ∂ν) := by
  let _ := timed_borel K
  let b := rep (Ideal.Quotient.mk P x)
  let F (y : Y) (c : 𝓞 K) := W (readIdeal e T hT y.2 + Ideal.Quotient.mk T x) *
    (prediction μ (x : K) y - weight .liouville a * g (rowPull e ha c y))^2
  have hm : Measurable (fun y : Y => F y b) := by
    have hw := continuous_readIdeal e T hT (fun r => W (r + Ideal.Quotient.mk T x))
    exact (hw.comp continuous_snd).measurable.mul (((prediction_measurable μ _).sub
      (measurable_const.mul (hg.comp (measurable_rowPull e ha b)))).pow_const 2)
  calc
    _ = ∫ y, (Ideal.absNorm P : ℝ) * (markBase e a (timedData K (timedShift e b y)) *
        F y b) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [h.readIdeal_factor hT hP hTP] with y hy
      rw [map_add,Ideal.Quotient.factor_mk,hy,mul_assoc]
      exact row_representative e ha hP hgen rep hr x y (F y)
    _ = (Ideal.absNorm P : ℝ) * ∫ z, F (rowPush e a b z) b ∂ν := by
      rw [integral_const_mul,h.row_integral hΩ hb hR ha hν b (fun y => F y b) hm]
    _ = _ := by
      refine congrArg ((Ideal.absNorm P : ℝ) * ·) (integral_congr_ae ?_)
      filter_upwards [h.prediction_row hΩ hb hR ha hν b (i : K),hν.pull_push ha b] with z hp hs
      have hxx : (x : K) = (b : K) + (a : K) * i := by exact_mod_cast hx
      dsimp only [F]
      rw [residue_row_push e hT a b x i hx,hu,hxx,hp,hs,← mul_sub,mul_pow,
        pow_two (weight .liouville a),liouville_sign_mul ha,one_mul]

end SarnakK.OrdinaryLaw
