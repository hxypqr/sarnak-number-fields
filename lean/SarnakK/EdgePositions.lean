module

public import SarnakK.EdgeDisplacement
public import SarnakK.EdgeTestData

/-!
# The spatial hypotheses for the actual dense overlap graph
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open MeasureTheory NumberField NumberField.mixedEmbedding CompactFourier Frequency Hecke
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

local notation "V" => mixedEmbedding.mixedSpace K

variable (R : ArchPeriod K) [MeasurableSpace R.Torus] [BorelSpace R.Torus]
    (μ : Measure R.Torus) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

open MarkGraph
variable {U P : BallSupply K} {Z : Finset (𝓞 K)}
  {F : ↥Z → 𝓞 K → ℂ} {u H N : ℕ} {E : SimLift.Arcs Z (P.T (2^u))}
  {L X B C θ r A c κ : ℝ}

omit [MeasurableSpace R.Torus] [BorelSpace R.Torus] in
theorem rich_ratio (hL : 0 < L) (hX : 0 < X) (hB : 0 < B)
    (h : Rich Z (P.T (2^u)) E F H (2^u) N L X B C θ)
    (hδ : 8*L*(B*H) < c*r*X)
    {x y : ↥Z} {p q : ↥(P.T (2^u))} (he : ((x,q),(y,p)) ∈ E) :
    (R.point y.val * R.point q.val)⁻¹ * (R.point x.val * R.point p.val) ∈ R.ball (c*r) := by
  have hq : 0 < ((2^u:ℕ):ℝ) := by positivity
  have hx := band_point_ne hL hX (h.centre x.property)
  have hy := band_point_ne hL hX (h.centre y.property)
  have hp : p.val ≠ 0 := fun hz => (P.bounds _ _ p.property).1.ne_zero (by simp [hz])
  have hq' : q.val ≠ 0 := fun hz => (P.bounds _ _ q.property).1.ne_zero (by simp [hz])
  rw [← R.point_mul hy hq',← R.point_mul hx hp]
  have hhy : y.val*q.val ∈ annulus K (2*L) (X*((2^u:ℕ):ℝ)) :=
    band_dyadic_product hL (by positivity) (by rw [mul_div_cancel_right₀ _ hq.ne'])
      (h.centre y.property) q.property
  have hd := arch_upper (by positivity :
    0 ≤ 2*(2*((2^u:ℕ):ℝ))*(B*H)) (h.near _ he)
  change ‖arch K (p.val*x.val) - arch K (q.val*y.val)‖ ≤ _ at hd
  rw [mul_comm p.val,mul_comm q.val] at hd
  refine R.ratio_close (by positivity) (by positivity) (mul_ne_zero hx hp) hhy hd ?_
  exact lt_of_eq_of_lt (by ring) ((mul_lt_mul_of_pos_right hδ hq).trans_eq (by ring))

end SarnakK.PrimeTransfer.ArchPeriod
