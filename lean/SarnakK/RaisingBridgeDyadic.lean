module

public import SarnakK.RaisingBridgeBands
public import SarnakK.HeckeBridgeFrame

/-!
# Arithmetic inputs from the dyadic supply

The prime volume threshold for the harmonic error is polynomial.
The residue threshold already used by prime removal dominates this
polynomial, so the same radius works for the whole lift.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

theorem gridRadius_power (K : Type) [Field K] [NumberField K] (k : ℕ) :
    ∀ᶠ i : ℕ in atTop, ((2^i : ℕ) : ℝ)^k ≤ gridRadius K i := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
    (eventually_ge_atTop k)] with i hi
  let n := ((2^i : ℕ) : ℝ)
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (one_le_pow₀ (n := i) (by decide : 1 ≤ (2:ℕ)))
  have hn' := zero_lt_one.trans_le hn
  change n^k ≤ Real.exp (n^(Module.finrank ℚ K+1))
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  refine (mul_le_mul_of_nonneg_left (Real.log_le_self hn'.le)
    (Nat.cast_nonneg k : (0:ℝ) ≤ k)).trans ?_
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hn'.le).trans
    ((sq n).symm.trans_le (pow_le_pow_right₀ hn (by omega)))

theorem dyadic_band (H : BallSupply K) {a : ℝ}
    (hn : ∀ n, H.T n ⊆ annulus K a n) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ i : ℕ in atTop, ∀ {h : ℕ} {Y : ℝ},
      (∃ m : ℕ, h = 2^m) → gridRadius K i ≤ Y → PrimeBand (H.T (2^i)) i h a J Y := by
  obtain ⟨J,hJ,hf⟩ := H.frame
  refine ⟨J,hJ,?_⟩
  filter_upwards [hf] with i hi
  intro h Y hh hY
  obtain ⟨hne,hsize,hcard,hmesh,hvol⟩ := hi
  exact ⟨hne,fun p hp => (H.bounds _ p hp).1,H.inj _,hsize,hn _,hcard,hmesh h hh,hvol Y hY⟩

end SarnakK.PrimeTransfer
