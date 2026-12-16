module

public import SarnakK.MarkWaveCompact

/-!
# Averaging a complex observable along a central circle

The pairing is real-linear in the oscillating factor. Hence the
averaged problem still has one complex readout per fibre and the
same clipped tests.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Vertical Malcev Axis Hecke AddCircle MeasureTheory
open scoped Classical BigOperators

local notation "𝕋" => AddCircle (1:ℝ)
local notation "μ" => @haarAddCircle 1 inferInstance

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {N k : ℕ} {P : Finset (𝓞 K)} {w : Track ↥(cube e N)}

theorem mean_dot {f : 𝕋 → ℂ} (h : Continuous f) (a b : ℂ) :
    mean (fun z => dot (a*f z) b) = dot (a * (∫ z, f z ∂μ)) b := by
  have hd (x : ℂ) : dot x b = (x * star b).re := by simp [dot]
  have hi : Integrable (fun z => a*f z*star b) μ := integrable_circle ((continuous_const.mul h).mul continuous_const :
    Continuous fun z => a*f z*star b)
  simp only [mean,hd]
  exact (integral_re hi).trans (by rw [integral_mul_const,integral_const_mul]; rfl)

theorem motion_continuous {X : Type} {f : X → ℂ} {L : ℝ} (c : CircleShift X)
    (hL : 0 ≤ L) (h : ∀ x z, ‖f x - f (c.act z x)‖ ≤ L * ‖z‖) (x : X) :
    Continuous (fun z => f (c.act z x)) := by
  apply LipschitzWith.continuous (K := ⟨L,hL⟩)
  apply LipschitzWith.of_dist_le_mul
  intro z t
  rw [dist_eq_norm,dist_eq_norm,norm_sub_rev z t]
  have he := h (c.act z x) (t-z)
  rwa [← c.add,sub_add_cancel] at he

namespace Fibre

variable {b : Letter} {j : Fin b.data.dim}

def meanRead (b : Letter) (j : Fin b.data.dim) (x : Base j) : ℂ :=
  ∫ z : 𝕋, Axis.read j b.F (x,z) ∂μ

theorem meanRead_bound (b : Letter) (j : Fin b.data.dim) (x : Base j) :
    ‖meanRead b j x‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq
    (by rw [probReal_univ,mul_one])
  filter_upwards with z
  exact b.obs.unit _

def averaged (e : Coordinates K) (b : Letter) (j : Fin b.data.dim) : Fibre K where
  X := Base j
  paths := (fun f => Prod.fst ∘ f) '' (cylinder e b j).paths
  read := meanRead b j
  bounded := meanRead_bound b j
  rank := b.data.dim - 1

theorem average_evaluate (hj : ∀ i, i ≤ j) (hc : Axis.Central b.data.chart j)
    (a : ℂ) (B : Fin k → LinearCut K) (v : ↥(cube e N)) (x : w.Y × Base j) :
    (productShift w.Y j).average ((cylinder e b j).evaluate w a B v) (x.1,(x.2,0)) =
      (averaged e b j).evaluate w a B v x := by
  have h := motion_continuous (circle j) b.data.nonneg
    (read_variation hj b.obs b.data.nonneg hc) (x.2,0)
  have h' : Continuous (fun z : 𝕋 => Axis.read j b.F (x.2,z)) := by simpa [circle] using h
  simp only [CircleShift.average,productShift,circle,add_zero,evaluate]
  by_cases hB : ∀ i, cutAt (B i) v.val
  · simp only [ite_eq_left hB]
    exact mean_dot h' a (w.read x.1)
  simp [hB,dot,mean]

end Fibre
end SarnakK.PrimeTransfer.MarkWave
