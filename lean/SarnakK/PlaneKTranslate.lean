module

public import SarnakK.PlaneKInverse
public import SarnakK.MixedKDisplacement

/-!
# Exact logarithmic translations on a rich edge

Multiplication in mixed space intertwines with the extended multiplication
on the time lattice. The displacement uses the order of the labels in
the graph, so the second phase is translated by the negative displacement.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open OrdinaryLaw SimLift MarkGraph

theorem timeMul_arch (e : Coordinates K) (p : 𝓞 K) (v : V) :
    timeMul e p ((arch_time_coordinates e).choose v) =
      (arch_time_coordinates e).choose (arch K p * v) := by
  let b := mixedEmbedding.latticeBasis K
  have he (i) : b i = arch K (RingOfIntegers.basis K i) := by
    change mixedEmbedding.latticeBasis K i =
      mixedEmbedding K (algebraMap (𝓞 K) K (RingOfIntegers.basis K i))
    rw [mixedEmbedding.latticeBasis_apply,integralBasis_apply]
  rw [← b.sum_repr v]
  simp only [map_sum,Finset.mul_sum,mul_smul_comm,map_smul,he,
    ← map_mul (arch K),(arch_time_coordinates e).choose_spec,timeMul_raw]

theorem timeMul_chartTime (e : Coordinates K) (p x : 𝓞 K) (T : ℝ) (u : J → ℝ) :
    timeMul e p (chartTime e x T u) = chartTime e (x*p) T u := by
  rw [chartTime,chartTime,timeMul_arch,map_mul (arch K),← mul_assoc,mul_comm (arch K x)]

theorem chartTime_translate (e : Coordinates K) {x y : 𝓞 K} {T : ℝ} (ht : T ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hh : ‖(embedUnit y/embedUnit x).val-1‖ ≤ 1/2) (u : J → ℝ) :
    chartTime e x T u = chartTime e y T (-(T • logCoord (embedUnit y/embedUnit x)) + u) := by
  let a := embedUnit y / embedUnit x
  have ha : expCoord K (logCoord a) = a := Units.ext (expValue_logCoord hh)
  have he : arch K y * expValue K (-(logCoord a)) = arch K x := by
    change arch K y * (expCoord K (-(logCoord a))).val = arch K x
    rw [expCoord_neg,ha,← embedUnit_val hy,← Units.val_mul,← embedUnit_val hx]
    unfold a
    rw [inv_div,mul_comm,div_mul_cancel]
  rw [chartTime,chartTime,smul_add,smul_neg,inv_smul_smul₀ ht,expValue_add,← mul_assoc,he]

variable {P : BallSupply K} {Z : Finset (𝓞 K)}
  {F : ↥Z → 𝓞 K → ℂ} {u H N : ℕ} {E : Arcs Z (P.T (2^u))}
  {L X B C θ : ℝ}

theorem rich_translation (e : Coordinates K)
    (hL : 0 < L) (hX : 0 < X) (hB : 0 < B) (hH : 0 < H)
    (h : Rich Z (P.T (2^u)) E F H (2^u) N L X B C θ) (hroom : 16*L*B ≤ X/H)
    {x y : ↥Z} {p q : ↥(P.T (2^u))} (he : ((x,q),(y,p)) ∈ E) :
    let T := X/H
    let Δ := logDisplacement T ((x,q),(y,p))
    ‖Δ‖ ≤ 16*L*B ∧ ∀ v : J → ℝ, timeMul e p.val (chartTime e x.val T v) =
      timeMul e q.val (chartTime e y.val T (-Δ + v)) := by
  have H' : 0 < (H:ℝ) := by exact_mod_cast hH
  have hq : 0 < ((2^u:ℕ):ℝ) := by positivity
  have hx := band_point_ne hL hX (h.centre x.property)
  have hy := band_point_ne hL hX (h.centre y.property)
  have hp : p.val ≠ 0 := fun hz => (P.bounds _ _ p.property).1.ne_zero (by simp [hz])
  have hq' : q.val ≠ 0 := fun hz => (P.bounds _ _ q.property).1.ne_zero (by simp [hz])
  have hhx : x.val*p.val ∈ annulus K (2*L) (X*((2^u:ℕ):ℝ)) :=
    band_dyadic_product hL (by positivity) (by rw [mul_div_cancel_right₀ _ hq.ne'])
      (h.centre x.property) p.property
  have hd := arch_upper (by positivity : 0 ≤ 2*(2*((2^u:ℕ):ℝ))*(B*H)) (h.near _ he)
  change ‖arch K (p.val*x.val) - arch K (q.val*y.val)‖ ≤ _ at hd
  rw [mul_comm p.val,mul_comm q.val,norm_sub_rev] at hd
  have hz : ‖(embedUnit (y.val*q.val) / embedUnit (x.val*p.val)).val-1‖ ≤ 8*L*B/(X/H) := by
    apply (mixed_ratio_bound (by positivity) (by positivity) (mul_ne_zero hy hq') hhx hd).trans_eq
    field_simp
    ring
  have ht : 0 < X/H := by positivity
  constructor
  · rw [logDisplacement,_root_.norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_comm]
    exact (le_div_iff₀ ht).mp (rich_log_bound hL hX hB hH h hroom he)
  intro v
  rw [timeMul_chartTime,timeMul_chartTime]
  exact chartTime_translate e ht.ne' (mul_ne_zero hx hp) (mul_ne_zero hy hq')
    (hz.trans ((div_le_iff₀ ht).mpr (by linarith))) v

end SarnakK.PrimeTransfer.ArchPeriod
