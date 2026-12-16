module

public import SarnakK.RealizeKPairInterpolation

/-!
# From small scalar increments to a bound on an enlarged real ball

Subtracting the first value gives uniform control on the positive
grid. The same interpolated bound at zero then controls the missing
constant of integration, even though zero is outside the grid.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev SimLift OrdinaryLaw Lifting Lifting.Interpolation
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {d D n a b L : ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

def boxPower (d n : ℕ) := (1+16*d)*n

theorem box_power (hD : 2 ≤ D) (hd : d+1 ≤ D) (n : ℕ) :
    boxCost d n ((D:ℝ)^13) ≤ (D:ℝ)^boxPower d n := by
  have h₁ : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have h₂ : (2:ℝ) ≤ D := by exact_mod_cast hD
  have h₃ : (d:ℝ)+1 ≤ D := by exact_mod_cast hd
  have h₄ : (D:ℝ)^13+1 ≤ (D:ℝ)^14 := by
    rw [pow_succ' (D:ℝ) 13]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (by positivity))
    rw [two_mul]
    exact add_le_add le_rfl (one_le_pow₀ h₁)
  have h₅ : amp d ((D:ℝ)^13) ≤ (D:ℝ)^16 := by
    unfold amp
    refine (mul_le_mul (mul_le_mul h₂ h₃ (by positivity) (by positivity))
      h₄ (by positivity) (by positivity)).trans_eq ?_
    rw [← sq,← pow_add]
  rw [boxCost,boxPower,pow_mul _ _ n]
  apply pow_le_pow_left₀ (growth_nonneg (by positivity))
  rw [growth,pow_add (D:ℝ) 1,pow_one,pow_mul]
  exact mul_le_mul h₃ (pow_le_pow_left₀ (amp_nonneg (by positivity)) h₅ _)
    (by unfold amp; positivity) (by positivity)

theorem add_power (hD : 2 ≤ D) (a b : ℕ) :
    (D:ℝ)^a + (D:ℝ)^b ≤ (D:ℝ)^(a+b+1) := by
  have h₁ : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have h₂ : (2:ℝ) ≤ D := by exact_mod_cast hD
  rw [pow_succ']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (by positivity))
  rw [two_mul]
  exact add_le_add (pow_le_pow_right₀ h₁ (Nat.le_add_right _ _))
    (pow_le_pow_right₀ h₁ (Nat.le_add_left _ _))

def variationPower (d n a b : ℕ) := (boxPower d n + (1+b) + 1) + a + 1

theorem variation (hD : 2 ≤ D) (hd : d+1 ≤ D) (hk : dK ≤ D) (hl : D ≤ L)
    {f : V → ℝ} (hf : PolyFn d f) (h₀ : |f 0| ≤ (D:ℝ)^a)
    (hi : Increments e L ((D:ℝ)^b) (fun t => f (rawTime e t)))
    {x : V} (hx : ‖x‖ ≤ (D:ℝ)^13 * L) :
    |f x| ≤ (D:ℝ)^variationPower d dK a b := by
  let c := f (rawTime e (firstPoint e))
  let y := boxPower d dK + (1+b)
  have hu (t) (ht : t ∈ cube e L) :
      |f (rawTime e (firstPoint e + t)) - c| ≤ (D:ℝ)^(1+b) := by
    refine (hi.total (by omega) (by positivity) ht).trans ?_
    rw [pow_add,pow_one]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
  have hv (z : V) (hz : ‖z‖ ≤ (D:ℝ)^13 * L) : |f z - c| ≤ (D:ℝ)^y := by
    refine (poly_ball (hf.sub (PolyFn.const _ c)) (hd.trans hl) (by positivity) hu hz).trans ?_
    exact (mul_le_mul_of_nonneg_right (box_power hD hd dK) (by positivity)).trans_eq
      (pow_add _ _ _).symm
  have h₂ : (2:ℝ) ≤ D := by exact_mod_cast hD
  have hz := hv 0 (by rw [norm_zero]; positivity)
  have hdif : |f x-f 0| ≤ (D:ℝ)^(y+1) := by
    rw [pow_succ']
    refine (abs_sub_le (f x) c (f 0)).trans ?_
    rw [abs_sub_comm c]
    exact (add_le_add (hv x hx) hz).trans
      ((two_mul _).symm.trans_le (mul_le_mul_of_nonneg_right h₂ (by positivity)))
  have hu' : |f x| ≤ |f x-f 0| + |f 0| := by
    simpa only [sub_add_cancel] using abs_add_le (f x-f 0) (f 0)
  exact hu'.trans ((add_le_add hdif h₀).trans (add_power hD _ _))

end SarnakK.PrimeTransfer.MarkWave.NilPair
