module

public import SarnakK.SignBridgeStep

/-!
# Passing from a single fitted test to the mixed row estimate

After the conditional mean has been smoothed, a constant family
equal to the fitted test gives the same average. Its diagonal and
the diagonal of the pulls are both bounded by the maximal weight
times the individual energy cap.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : DilationBand ι E)

theorem DilationBand.mean_const (a : E) : U.mean (fun _ => a) = a := by
  rw [DilationBand.mean,← Finset.sum_smul,U.mass,one_smul]

theorem DilationBand.constant_mixed {a b : E} {w G r : ℝ}
    (hs : ∀ i j, i ≠ j → inner ℝ (U.push i a) (U.push j a) =
      inner ℝ (U.pull j a) (U.pull i a))
    (hw : ∀ i, U.w i ≤ w) (ha : ∀ i, ‖U.pull i a‖^2 ≤ G) (hb : ‖b‖^2 ≤ G)
    (hr : |‖b‖^2 - ‖U.lower a‖^2| ≤ r) :
    |U.mixed (fun _ => b) - U.mixed (fun i => U.push i a)| ≤ r + w * G := by
  have he : U.mixed (fun i => U.push i a) = U.mixed (fun i => U.pull i a) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · rw [ite_eq_left hij,ite_eq_left hij]
    · rw [ite_eq_right hij,ite_eq_right hij,hs i j hij,real_inner_comm]
  have hf := U.diagonal_bound (fun i => U.pull i a) hw ha
  have hg := U.diagonal_bound (fun _ => b) hw (fun _ => hb)
  have hm := U.split (fun _ => b)
  rw [U.mean_const] at hm
  rw [DilationBand.lower,U.split] at hr
  rw [he]
  exact abs_le.mpr (by
    constructor <;> linarith only [(abs_le.mp hr).1,(abs_le.mp hr).2,hm,hf.1,hf.2,hg.1,hg.2])

namespace Harmonic
open NumberField PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)
variable {Ω P Q T F S : Finset (𝓞 K)} {A C : 𝓞 K → ℂ} {G r : ℝ}

theorem mean_const (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (C : Test) :
    mean P (fun _ => C) = C := by
  rw [mean,← Finset.sum_smul,bandWeights_sum hne hp,one_smul]

omit [NumberField K] in
theorem fits_zero (Ω P : Finset (𝓞 K)) : Fits Ω P (0 : Test) :=
  ⟨⟨fun _ => rfl,rfl,fun _ _ => rfl⟩,fun _ _ _ h => (h rfl).elim,fun _ _ _ h => (h rfl).elim⟩

theorem Layers.constant_mixed (l : Layers Ω P Q T F S) (ha : Fits Ω P A)
    (hc : InWindow Ω C) (hpull : ∀ i : ↥P, testEnergy (primePull i.val A) ≤ G)
    (hout : testEnergy C ≤ G) (hr : |testEnergy C - testEnergy (lower P A)| ≤ r) :
    |mixed P (fun _ => C) - mixed P (fun i => primePush i.val A)| ≤ r + 2 / P.card * G := by
  rw [← band_mixed l.left l.p (fun _ => hc),← ha.mixed_push l.left l.p]
  refine (band Ω P l.left l.p).constant_mixed (ha.distinct l.left l.p l.injective)
    (fun i => primeWeight_card l.left l.p l.size i.val i.property) ?_ ?_ ?_
  · intro i
    rw [ha.pull_apply,(ha.pull i.property).norm]
    exact hpull i
  · rw [hc.norm]
    exact hout
  · rw [hc.norm,band_lower,ha.recover,ha.lower_inWindow.norm]
    exact hr

end Harmonic
end SarnakK.WeightedDescent
