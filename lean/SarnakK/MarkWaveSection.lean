module

public import SarnakK.MarkWaveGauge
public import SarnakK.MarkWaveSignals
public import SarnakK.CornerShifts
public import SarnakK.HeckeBridgeRegular

/-!
# Compact sections and bounded speeds for a realized letter

The successive integral right shifts preserve the coset. The
pseudometric uses the displacement multiplied by the observable
scale, so the bound does not divide by that scale.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open NumberField Malcev
open scoped Classical BigOperators

namespace Malcev.Realization

variable {p : Presentation} {M : Realization p}

theorem Exact.prefix (h : M.Exact) (g : M.G) (z : Fin p.dim → ℤ) (n : ℕ) :
    ∃ y : M.G, (y : M.G ⧸ M.lattice) = g ∧
      M.law.coord y = prefixAction p.chart (M.law.coord g) z n := by
  induction n with
  | zero => exact ⟨g,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨y,hy,he⟩ := ih
    rw [prefixAction]
    split
    · rename_i hn
      let i : Fin p.dim := ⟨n,hn⟩
      refine ⟨y * M.gen i ^ z i,Eq.trans ?_ hy,?_⟩
      · symm
        apply QuotientGroup.eq.mpr
        rw [inv_mul_cancel_left]
        exact M.axis _ _
      rw [h.power,he]
    exact ⟨y,hy,he⟩

theorem Exact.representative (h : M.Exact) (x : M.G ⧸ M.lattice) :
    ∃ y : M.G, (y : M.G ⧸ M.lattice) = x ∧ ‖M.law.coord y‖ ≤ 1 := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨z,hz⟩ := latticeAction_reduce p.chart (M.law.coord g)
  obtain ⟨y,hy,he⟩ := h.prefix g z p.dim
  exact ⟨y,hy,by rw [he]; exact hz⟩

end Malcev.Realization

namespace PrimeTransfer.MarkWave
open Lifting

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {Y : GroupSignal e} {u v : ℕ}

structure CompactGauge (X : PolynomialSpace e) (u : ℕ) extends Gauge X.G where
  lift : ∀ x : X.Cosets, ∃ y : X.G, (y : X.Cosets) = x ∧ ‖X.coord y‖ ≤ 1
  small : ∀ x y, ‖X.coord x‖ ≤ 1 → ‖X.coord y‖ ≤ 1 →
    size (x*y⁻¹) ≤ u * ‖X.coord x - X.coord y‖

structure SignalGauge (Y : GroupSignal e) (u : ℕ) extends CompactGauge Y.space u where
  speed : ∀ x y : Y.space.G, ‖Y.read x - Y.read y‖ ≤ 2 * size (x*y⁻¹)

def SignalGauge.mono (a : SignalGauge Y u) (h : u ≤ v) : SignalGauge Y v where
  toGauge := a.toGauge
  lift := a.lift
  small x y hx hy := (a.small x y hx hy).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (norm_nonneg _))
  speed := a.speed

def SignalGauge.realization (e : Coordinates K) {b : Letter} {M : Realization b.data}
    (h : M.Exact) (hm : ∀ x y : Space b.data.dim, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      b.data.L * ‖b.data.chart.displacement x y‖ ≤ u * ‖x-y‖) :
    SignalGauge (GroupSignal.realization e b M) u where
  size g := min 1 (b.data.L * ‖M.law.coord g‖)
  nonneg _ := le_min zero_le_one (mul_nonneg b.data.nonneg (norm_nonneg _))
  lift := h.representative
  small x y hx hy := by
    refine (min_le_right _ _).trans ?_
    change b.data.L * ‖M.law.coord (x*y⁻¹)‖ ≤ u * ‖M.law.coord x - M.law.coord y‖
    rw [← h.diff]
    exact hm _ _ hx hy
  speed x y := by
    have hi := b.obs.lip (M.law.coord x) (M.law.coord y)
    rw [h.diff] at hi
    have hb := (norm_sub_le (b.F (M.law.coord x)) (b.F (M.law.coord y))).trans
      (add_le_add (b.obs.unit _) (b.obs.unit _))
    change ‖b.F (M.law.coord x)-b.F (M.law.coord y)‖ ≤ 2*min 1 (b.data.L * ‖M.law.coord (x*y⁻¹)‖)
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact le_min (hb.trans_eq (by norm_num))
      (hi.trans (le_mul_of_one_le_left (mul_nonneg b.data.nonneg (norm_nonneg _)) (by norm_num)))

end PrimeTransfer.MarkWave
end SarnakK
