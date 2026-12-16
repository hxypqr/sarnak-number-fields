module

public import SarnakK.PrefixBridgeNominal
public import SarnakK.PrefixBridgePeriod
public import SarnakK.SeedParameters
public import SarnakK.SeedOffsets

/-!
# A prefix frame for the prepared arithmetic seed

At the end of the prefix the multiplier ideal is the seed ideal
times the selected label ideals. Its nominal norm is comparable to
the true norm with a constant depending only on the field.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open NumberField Seed CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
    {a : 𝓞 K} {n : ℕ} {α γ : ℝ} (P : Prepared a n α γ)
    (C : CutData P.D) (η : ProductIndex K → (𝓞 K)ˣ) (S : EntropySlots K)

structure PrefixSeeds (P : Prepared a n α γ) (S : EntropySlots K) : Prop where
  pair : Pairwise (fun i j => IsCoprime (S.ideals i) (S.ideals j))
  prime : ∀ i, (S.ideals i).IsPrime
  large : ∀ i, normCap K P.D.m < Ideal.absNorm (S.ideals i)
  generated : ∀ t, ∃ z : 𝓞 K, Ideal.span {z} = S.ideals t
  width : ∀ b : S.Tuple, ∀ d : ∀ s, S.I s (b s),
    (∏ s, (Ideal.absNorm (S.p s (b s) (d s)) : ℝ)) ≤ 3/2 * S.spanSize b

variable {P S} (B : PrefixSeeds P S)

def PrefixSeeds.frame : PrefixFrame S.ideals (C.seed η).seedIdeal :=
  (S.seedPaths (C.seed η) (zero_lt_one.trans_le (prefixSeedScale_one K P.valid))
    (fun x => (P.family_range η x.val x.property).1) B.pair
    (prefix_period_coprime P η S.ideals
      (fun i => Ideal.prime_of_isPrime (S.ne i) (B.prime i)) B.large)
    B.generated).frame

theorem PrefixSeeds.law (s : S.S) (j : S.J s) :
    (B.frame C η).p s j = slotWeights (S.I s) (S.x s) j := rfl

theorem PrefixSeeds.scale (b : S.Tuple) :
    (B.frame C η).scale b = prefixSeedScale K P.D.m * S.spanSize b := rfl

theorem PrefixSeeds.variance (h : ∑ s, (S.v s)⁻¹ ≤ 1/12) :
    (B.frame C η).variance ≤ 12 * ∑ s, (S.v s)⁻¹ :=
  S.prefix_variance (B.frame C η) (B.law C η) h

theorem PrefixSeeds.missing :
    (B.frame C η).missing ≤ C.lowerError + C.upperError := by
  let _ := @Fintype.ofFinite (𝓞 K ⧸ P.D.period η)
    ((Ideal.absNorm_ne_zero_iff _).mp (Ideal.absNorm_eq_zero_iff.not.mpr (P.D.period_ne η)))
  exact C.mass_loss η

theorem prefix_seed_injective : Function.Injective (C.seed η).seedIdeal :=
  fun _ _ h => Subtype.ext (P.D.ideal_inj η (Subtype.property _) (Subtype.property _) h)

theorem PrefixSeeds.shape (u : PrefixPath ↥(C.seed η).P S.I) :
    (Ideal.absNorm (Ideal.span {(B.frame C η).d u}) : ℝ) ≤
      prefixSeedRatio K * (B.frame C η).scale (prefixTuple u) := by
  have hseed (x : ↥(C.seed η).P) :
      (Ideal.absNorm ((C.seed η).seedIdeal x) : ℝ) ≤ normCap K P.D.m :=
    Nat.cast_le.mpr (P.family_range η x.val x.property).2
  rw [B.scale C η,← mul_assoc,prefixSeedRatio_mul,mul_assoc]
  exact S.prefix_shape (B.frame C η) hseed B.width u

end SarnakK.OrdinaryLaw
