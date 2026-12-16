module

public import SarnakK.Packing
public import SarnakK.TimedBoxMass

/-!
# A uniform ideal divisibility estimate on centered boxes

The nonzero condition is essential for moduli much larger than the
box radius. The underlying packing estimate permits arbitrary norms.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan
open NumberField Filter PrimeTransfer OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem typeI_packing (e : Coordinates K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ I : Ideal (𝓞 K), I ≠ 0 →
      (((centredBox e N).filter (fun x => x ≠ 0 ∧ I ∣ Ideal.span {x})).card : ℝ) ≤
        C * (N:ℝ)^dK / I.absNorm := by
  obtain ⟨C,hC,h⟩ := ideal_packing e (closedBall 0 1) isBounded_closedBall 1 0 one_ne_zero
  refine ⟨C,hC,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_gt_atTop 0]
    with N hN h₀ I hi
  have hh := hN I hi
  rw [region_closedBox e zero_le_one (Nat.cast_pos.mpr h₀),one_mul] at hh
  simpa only [one_mul,add_zero,Ideal.dvd_span_singleton] using hh

end SarnakK.PrimeClasses.Kai.Vaughan
