module

public import SarnakK.PowerImagePrime
public import SarnakK.PrimePowerLoss
public import SarnakK.ScalarOrbit

/-!
# Uniform lower bound for the orbit of a vector of exact order b

The implicit constant depends on the homogeneous degree alone.
All positive moduli are allowed, including even moduli and one.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrbitOrders
open SarnakK.PowerImage

def loss (d : ℕ) : ℕ := ((2 * (2 * d)) ^ 2) ^ ((2 * (2 * d)) ^ 2)

theorem power_size_bound {d b : ℕ} (hd : 0 < d) (hb : 0 < b) :
    b ≤ loss d * (PowerImage.size d b) ^ 2 := by
  exact square_bound (PowerImage.size d) (B := 2*d) (by positivity) hb.ne'
    (size_primeFactors d hb) (fun _ _ hp _ => totient_le_prime_power hp hd)

variable {G A : Type} [AddCommGroup G] [CommGroup A] [Finite A] [MulAction A G]
    {b d : ℕ}

theorem orbit_size_bound (z : G) (hb : 0 < b) (hz : addOrderOf z = b) (hd : 0 < d)
    (f : (ZMod b)ˣ → A) (hf : ∀ a, f a • z = (a.val.val ^ d) • z) :
    b ≤ loss d * Nat.card (A ⧸ MulAction.stabilizer A z) ^ 2 :=
  (power_size_bound hd hb).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (scalar_orbit_lower z hb hz d f hf) 2))

/-- An expansion estimate t ≤ ε + C / |orbit| with 2ε ≤ t
bounds the denominator. Multiplying by t² avoids division by t. -/
theorem denominator_bound (z : G) (hb : 0 < b) (hz : addOrderOf z = b) (hd : 0 < d)
    (f : (ZMod b)ˣ → A) (hf : ∀ a, f a • z = (a.val.val ^ d) • z)
    {t C ε : ℝ} (ht : 0 ≤ t) (he : 2 * ε ≤ t)
    (h : t ≤ ε + C / Nat.card (A ⧸ MulAction.stabilizer A z)) :
    (b : ℝ) * t ^ 2 ≤ (loss d : ℝ) * (2 * C) ^ 2 := by
  let n := Nat.card (A ⧸ MulAction.stabilizer A z)
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hbt : (b : ℝ) ≤ (loss d : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast orbit_size_bound z hb hz hd f hf
  have hu : (n : ℝ) * t ≤ 2 * C := by
    have hc : t - ε ≤ C / (n : ℝ) := by
      change t ≤ ε + C / (n : ℝ) at h
      linarith
    have h' := (le_div_iff₀ hn).mp hc
    nlinarith only [h',mul_le_mul_of_nonneg_left he hn.le]
  calc
    _ ≤ (loss d : ℝ) * (n : ℝ) ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hbt (sq_nonneg _)
    _ = (loss d : ℝ) * ((n : ℝ) * t) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) (by positivity)

end SarnakK.OrbitOrders
