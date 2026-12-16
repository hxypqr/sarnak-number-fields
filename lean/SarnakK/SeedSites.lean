module

public import SarnakK.RowBridgeMake
public import SarnakK.SeedRadius
public import SarnakK.SeedWord

/-!
# Comparison of the initial time and site volumes
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

open OrdinaryLaw PrimeTransfer Metric MeasureTheory
variable {K : Type} [Field K] [NumberField K]
    {e : Coordinates K} {T : ℕ → ℝ} {U : Ultrafilter ℕ}
    {W : EntropyWindow e T U} {m : ℕ} {R : ℝ}
local notation "dK" => Module.finrank ℚ K
local notation "X" => (Fin (Module.finrank ℚ K) → ℝ)

abbrev InitialShape (W : EntropyWindow e T U) (m : ℕ) (R : ℝ) :=
  WindowShape e W 1 ((radius m:ℝ)*R) ((radius m)^2)

theorem initial_shape (e : Coordinates K) (hT : Tendsto T (U : Filter ℕ) atTop)
    {R : ℝ} (hR : 0 < R) (m : ℕ) :
    ∃ W : EntropyWindow e T U, InitialShape W m R :=
  make_window e hT one_ne_zero (mul_pos (Nat.cast_pos.mpr (radius_pos _)) hR) _

variable (h : InitialShape W m R)
include h

theorem InitialShape.region_eq :
    W.region = closedBall (0 : X) ((radius m:ℝ)*R) := by
  rw [h.region,show ⇑(timeMul e (1:𝓞 K)) = id from funext (timeMul_one_apply e),Set.image_id]

theorem InitialShape.volume (hT : Tendsto T (U : Filter ℕ) atTop) :
    W.law.real Set.univ = (normScale K m:ℝ) * (2*R)^dK := by
  rw [h.mass hT,Ideal.span_singleton_one,← Ideal.one_eq_top,map_one,Nat.cast_one,one_mul,
    show (2:ℝ)*((radius m:ℝ)*R) = (radius m:ℝ)*(2*R) by ring,mul_pow,radius_real_pow]

theorem InitialShape.site_bound (i : W.V) :
    ‖rawTime e (W.site i)‖ ≤ 2*(radius m:ℝ)^2 := by
  obtain ⟨t,ht,he⟩ := h.outer i
  have hp : 1 ≤ (radius m:ℝ) := by exact_mod_cast (radius_pos m)
  rw [timeMul_one_apply] at he
  rw [← he]
  rw [Nat.cast_pow] at ht
  linarith only [ht,one_le_pow₀ hp (n:=2)]

theorem InitialShape.site_count :
    (normScale K m:ℝ)^2 ≤ (Fintype.card W.V:ℝ) := by
  rw [h.card,Ideal.span_singleton_one,← Ideal.one_eq_top,map_one,one_mul,Nat.cast_pow,
    ← radius_real_pow,← pow_mul,Nat.mul_comm dK 2,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  linarith only [sq_nonneg (radius m:ℝ)]

end SarnakK.Seed
