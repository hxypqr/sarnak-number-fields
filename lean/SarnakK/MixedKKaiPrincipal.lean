module

public import SarnakK.MixedKKaiScale
public import SarnakK.RowSignIdealPower
public import SarnakK.IdealPair

/-!
# Pointwise control of the principal von Mangoldt weight
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


open OrdinaryLaw

theorem principal_polylog (e : Coordinates K) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ centredBox e N,
      |principalMangoldt x| ≤ Real.log (N:ℝ) ^ 2 := by
  obtain ⟨C,hC,hcap⟩ := coordinate_norm_cap e
  have hlog : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,hlog.eventually (eventually_ge_atTop
    ((dK:ℝ)+1)),hlog.eventually (eventually_ge_atTop (Real.log C))] with N hN hL hC'
  intro x hx
  rw [abs_of_nonneg (principalMangoldt_nonneg _)]
  by_cases hΛ : principalMangoldt x = 0
  · rw [hΛ]
    exact sq_nonneg _
  have hnorm := hcap (N:ℝ) (by positivity) x (by
    intro j
    have h := (mem_centredBox e N x).mp hx j
    rw [Nat.floor_natCast] at h
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast h)
  refine le_trans (b:=Real.log (C * (N:ℝ)^dK)) ?_ ?_
  · by_cases hp : Prime (Ideal.span {x})
    · rw [principalMangoldt_prime hp]
      apply Real.log_le_log _ hnorm
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero
        (mt Ideal.absNorm_eq_zero_iff.mp (by rw [← Ideal.zero_eq_bot]; exact hp.ne_zero)))
    exact (proper_power_bounds hp hΛ hnorm).1
  rw [Real.log_mul hC.ne' (by positivity),Real.log_pow]
  change _ ≤ Real.log (N:ℝ) at hC' hL
  nlinarith [(show (0:ℝ) ≤ dK by positivity)]

end SarnakK.PrimeClasses.Kai
