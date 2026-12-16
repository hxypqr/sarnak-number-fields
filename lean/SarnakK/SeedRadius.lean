module

public import SarnakK.SeedRange

/-!
# Common radius of the seed time window
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

def radius (m : ℕ) := (2:ℕ)^(2*m^5)

theorem radius_pos (m : ℕ) : 0 < radius m := by unfold radius; positivity

theorem radius_pow (K : Type) [Field K] [NumberField K] (m : ℕ) :
    radius m ^ Module.finrank ℚ K = normScale K m := by
  rw [normScale,base,radius,← pow_mul,← pow_mul,Nat.mul_comm]

theorem radius_real_pow (K : Type) [Field K] [NumberField K] (m : ℕ) :
    (radius m:ℝ)^Module.finrank ℚ K = (normScale K m:ℝ) := by
  exact_mod_cast radius_pow K m

theorem radius_tendsto : Tendsto radius atTop atTop := by
  have hm : Tendsto (fun n : ℕ => n^5) atTop atTop := (tendsto_pow_atTop (by decide : (5:ℕ) ≠ 0))
  have hu : Tendsto (fun m : ℕ => 2*m^5) atTop atTop := by
    refine tendsto_atTop_mono (f := fun m : ℕ => m^5) (fun m => ?_) hm
    omega
  exact (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)).comp hu

end SarnakK.Seed
