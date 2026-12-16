module

public import SarnakK.MarkWaveMetric
public import SarnakK.MarkWaveNilMetric
public import SarnakK.MarkWaveClass

/-!
# The initial product belongs to a bundle kernel class

The only class-specific condition is the structural predicate on
the product with the chosen metric. The bound on the section, the
global lift, and regularity of all clipped tests are automatic.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Lifting
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {Z : GroupPath e} {Y : GroupSignal e} {N k u r n : ℕ} {P : Finset (𝓞 K)}
    {R : Bundle.Predicate K}

theorem GroupPath.projected (Z : GroupPath e) (Y : GroupSignal e) (r : ℕ) :
    (Z.bundle Y r).Projected (Z.bundle Y r).base :=
  ⟨fun x => (Z.path x,1),⟨Z.mem,Y.space.paths.one_mem⟩,fun _ => rfl⟩

namespace SignalGauge

def Shape (R : Bundle.Predicate K) (a : SignalGauge Z.toGroupSignal u)
    (b : SignalGauge Y u) (r n : ℕ) : Prop :=
  let _ : PseudoMetricSpace (Z.space.G × Y.space.G) := (a.joint b).toGauge.metric
  let _ : IsIsometricSMul (Z.space.G × Y.space.G)ᵐᵒᵖ (Z.space.G × Y.space.G) :=
    (a.joint b).toGauge.isometric
  R (Z.bundle Y r) n u

theorem Shape.holds {a : SignalGauge Z.toGroupSignal u} {b : SignalGauge Y u}
    (h : Shape R a b r n) (hr : 0 < r) (hp : ∀ d : ↥P, d.val ≠ 0)
    (hk : k ≤ u) (hu : 4 ≤ u) (hm : Fintype.card (Z.space.product Y.space).I ≤ u) :
    (Bundle.Kernel e R).holds (Z.problem Y r k P N) n ((u+1)^2) := by
  let _ : PseudoMetricSpace (Z.space.G × Y.space.G) := (a.joint b).toGauge.metric
  let _ : IsIsometricSMul (Z.space.G × Y.space.G)ᵐᵒᵖ (Z.space.G × Y.space.G) :=
    (a.joint b).toGauge.isometric
  have hD : Bundle.Data R (Z.bundle Y r) n u :=
    ⟨h,⟨_,hm,⟨(a.joint b).boundedSection⟩⟩,Z.projected Y r,fun he => False.elim (hr.ne' he)⟩
  exact hD.holds (N := N) hp (tests := (Z.problem Y r k P N).tests)
    (a.regular (P := P) (N := N) (r := r) b hk hu) le_rfl

end SignalGauge

end SarnakK.PrimeTransfer.MarkWave
