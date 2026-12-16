module

public import SarnakK.SeedCounts

/-!
# Accounting for the complete transmitted message
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {a : 𝓞 K}
    {n R ℓ : ℕ} {α γ : ℝ} (P : Prepared a n α γ)

theorem normCap_pos (K : Type) [Field K] [NumberField K] (m : ℕ) : 0 < normCap K m :=
  pow_pos (lt_trans zero_lt_one (base_gt K)) _

def payloadBits (K : Type) [Field K] [NumberField K] (p : ℕ) (b : ℝ) :=
  (p:ℝ) * Real.log 2 + p * (Module.finrank ℚ K : ℝ) * (b + Real.log (p+1:ℝ))

theorem payloadBits_eq (K : Type) [Field K] [NumberField K] (p : ℕ) {B : ℕ}
    (hB : 0 < B) :
    Real.log ((2^p * ((B * (p+1)) ^ Module.finrank ℚ K) ^ p : ℕ) : ℝ) =
      payloadBits K p (Real.log B) := by
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,Real.log_pow,
      Real.log_pow,Real.log_mul (by positivity) (by positivity),payloadBits]
  ring

set_option maxHeartbeats 1200000 in
theorem Prepared.message_log (C : CutData P.D) (η : ProductIndex K → (𝓞 K)ˣ) (p : ℕ) :
    Real.log (2 * ((C.seed η).messageBound p (normCap K P.D.m) : ℝ)) ≤
      Real.log 2 + (((P.D.family η).card:ℝ) + (P.D.S ∪ P.D.L).card) *
        Real.log (normCap K P.D.m) +
      (P.D.family η).card * payloadBits K p (Real.log (normCap K P.D.m)) := by
  let B := normCap K P.D.m
  have hB : 0 < B := normCap_pos K _
  have hq : 0 < Ideal.absNorm (P.D.period η) :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (P.D.period_ne η))
  let b := 2^p * ((B * (p+1)) ^ Module.finrank ℚ K) ^ p
  have hb : 0 < b := by unfold b; positivity
  change Real.log (2 * ((Ideal.absNorm (P.D.period η) * b^(P.D.family η).card : ℕ) : ℝ)) ≤ _
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,← add_assoc,
    show Real.log b = payloadBits K p (Real.log B) from payloadBits_eq K p hB]
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  have hh := Real.log_le_log (Nat.cast_pos.mpr hq) (Nat.cast_le.mpr (P.period_upper η))
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_add] at hh
  exact hh

end SarnakK.Seed
