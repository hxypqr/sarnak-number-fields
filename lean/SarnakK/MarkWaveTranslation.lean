module

public import SarnakK.MarkWaveConjugate
public import SarnakK.MarkWaveNilMetric
public import SarnakK.HeckeBridgeNormalizeTest

/-!
# Control of left translation in the right invariant metric

The gauge is truncated at one. Conjugation need therefore be
estimated in coordinates only on a unit box.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Hecke Lifting
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {u v r s D m : ℕ}

structure CompactGauge.Translates (a : CompactGauge X u) (m : ℕ) : Prop where
  bounded : ∀ x, a.size x ≤ 1
  conjugate : ∀ x y, ‖X.coord x‖ ≤ 1 → a.size (x*y*x⁻¹) ≤ m * a.size y

namespace CompactGauge.Translates

variable {a : CompactGauge X u}

theorem mono (h : a.Translates m) (hm : m ≤ v) : a.Translates v :=
  ⟨h.bounded,fun x y hx => (h.conjugate x y hx).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (a.nonneg _))⟩

theorem translate (h : a.Translates m) (hm : 0 < m) {x : X.G} (hx : ‖X.coord x‖ ≤ 1) :
    let _ := a.toGauge.metric
    ∀ y z, dist (x*y) (x*z) ≤ m * dist y z := by
  let _ := a.toGauge.metric
  refine a.toGauge.maximal (f := fun y => x*y) (Nat.cast_pos.mpr hm) ?_
  intro y z
  refine (a.toGauge.delta_le _ _).trans ?_
  rw [mul_inv_rev,← mul_assoc,mul_assoc x y]
  exact h.conjugate x _ hx

theorem reps (h : a.Translates m) (hm : 0 < m) :
    let _ := a.toGauge.metric
    Representatives X.lattice m := by
  intro _ x
  obtain ⟨y,hy,hy'⟩ := a.lift (QuotientGroup.mk x)
  refine ⟨y,y⁻¹*x,QuotientGroup.eq.mp hy,(mul_inv_cancel_left _ _).symm,?_,h.translate hm hy'⟩
  exact (a.toGauge.delta_le _ _).trans ((h.bounded _).trans (by exact_mod_cast hm))

theorem realized (e : Coordinates K) {b : Letter} {M : Realization b.data}
    (h : NilSize M s D) (hr : b.data.dim ≤ r) (hL : 1 ≤ b.data.L) :
    (SignalGauge.of_size e (b := b) h).toCompactGauge.Translates (conjugateCost r s D) := by
  refine ⟨fun x => min_le_left _ _,?_⟩
  intro x y hx
  change ‖M.law.coord x‖ ≤ 1 at hx
  change min 1 (b.data.L * ‖M.law.coord (x*y*x⁻¹)‖) ≤
    (conjugateCost r s D:ℝ) * min 1 (b.data.L * ‖M.law.coord y‖)
  have hm : 1 ≤ (conjugateCost r s D:ℝ) := by exact_mod_cast conjugateCost_pos r s D
  by_cases hy : ‖M.law.coord y‖ ≤ 1
  · rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _),mul_one]
    refine le_min ((min_le_left _ _).trans hm) ((min_le_right _ _).trans ?_)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (law_conjugation h hr hx hy) b.data.nonneg
  rw [min_eq_left (one_le_mul_of_one_le_of_one_le hL (le_of_not_ge hy)),mul_one]
  exact (min_le_left _ _).trans hm

end CompactGauge.Translates
end SarnakK.PrimeTransfer.MarkWave
