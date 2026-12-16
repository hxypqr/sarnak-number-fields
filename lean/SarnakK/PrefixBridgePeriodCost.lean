module

public import SarnakK.PrefixBridgeCount
public import SarnakK.SeedCounts
public import SarnakK.SeedOffsets

/-!
# Reading the genuine seed period

Both the product family and the prime pool inject into the ideals
of norm at most the seed cap. Counting ideals controls their joint
logarithmic storage cost without estimating the reciprocal mass.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField Seed
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
    {a : 𝓞 K} {n : ℕ} {α γ : ℝ} (P : Prepared a n α γ)
    (η : ProductIndex K → (𝓞 K)ˣ)

theorem prefix_period_cost {H c : ℝ} (hc : PrefixIdealBound K c)
    (hH : 1 ≤ H) (hcap : (normCap K P.D.m : ℝ) ≤ H) :
    Real.log (Ideal.absNorm (P.D.period η)) ≤ 2*c * (H * Real.log (2*H)) := by
  have hfamily : ((P.D.family η).card : ℝ) ≤ c*H := by
    rw [← Fintype.card_coe]
    exact hc (fun x : ↥(P.D.family η) => Ideal.span {x.val})
      (fun _ _ he => Subtype.ext (P.D.ideal_inj η (Subtype.property _) (Subtype.property _) he))
      H hH (fun x => (Nat.cast_le.mpr (P.family_range η x.val x.property).2).trans hcap)
  have hpool : ((P.D.S ∪ P.D.L).card : ℝ) ≤ c*H := by
    rw [← Fintype.card_coe]
    exact hc (fun x : ↥(P.D.S ∪ P.D.L) => Ideal.span {x.val})
      (fun _ _ he => Subtype.ext (P.D.inj (Subtype.property _) (Subtype.property _) he))
      H hH (fun x => (Nat.cast_le.mpr (P.primes x.val x.property)).trans hcap)
  have hpos : 0 < (Ideal.absNorm (P.D.period η) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (P.D.period_ne η)))
  let t := (P.D.family η).card + (P.D.S ∪ P.D.L).card
  have ht : (t : ℝ) ≤ 2*c*H := by
    unfold t
    push_cast
    linarith only [hfamily,hpool]
  have hx : (Ideal.absNorm (P.D.period η) : ℝ) ≤ (2*H)^t := by
    refine (Nat.cast_le.mpr (P.period_upper η)).trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [hcap,hH]) t
  refine (Real.log_le_log hpos hx).trans ?_
  rw [Real.log_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (Real.log_nonneg (by linarith only [hH]))

end SarnakK.OrdinaryLaw
