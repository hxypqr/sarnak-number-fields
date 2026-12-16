module

public import SarnakK.PrefixBridgeSmooth
public import SarnakK.SeedPrepared
public import SarnakK.SeedPeriod

/-!
# Seed scales and the smoothness of the actual product period

The period contains every product and both prime lists. Its prime
divisors are bounded by the seed norm cap, independently of the unit
corrections. This gives coprimality with any subsequent prime slot.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField Seed
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

def prefixSeedScale (K : Type) [Field K] [NumberField K] (m : ℕ) : ℝ :=
  3/4 * normScale K m

def prefixSeedRatio (K : Type) [Field K] [NumberField K] : ℝ :=
  2 * (base K : ℝ)^2

theorem prefixSeedScale_one (K : Type) [Field K] [NumberField K] {m : ℕ} (hm : 2 ≤ m) :
    1 ≤ prefixSeedScale K m := by
  have h : 2 ≤ normScale K m := by
    exact (show 2 ≤ base K from base_gt K).trans
      (Nat.le_self_pow (show 2*m^5 ≠ 0 by
        have : 0 < m := by omega
        positivity) _)
  unfold prefixSeedScale
  linarith only [show (2:ℝ) ≤ normScale K m by exact_mod_cast h]

theorem prefixSeedRatio_one (K : Type) [Field K] [NumberField K] :
    1 ≤ prefixSeedRatio K := by
  have h : (1:ℝ) ≤ base K := by exact_mod_cast (base_gt K).le
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h)

theorem prefixSeedRatio_mul (K : Type) [Field K] [NumberField K] (m : ℕ) :
    prefixSeedRatio K * prefixSeedScale K m = (normCap K m : ℝ) * (3/2) := by
  unfold prefixSeedRatio prefixSeedScale normScale normCap
  rw [pow_add]
  push_cast
  ring

theorem PrefixSmooth.mul {q r : Ideal (𝓞 K)} {X : ℝ}
    (hq : PrefixSmooth q X) (hr : PrefixSmooth r X) : PrefixSmooth (q*r) X :=
  fun i hi h => (hi.dvd_or_dvd h).elim (hq i hi) (hr i hi)

theorem prefix_list_smooth {T : Finset (𝓞 K)} {M : ℕ}
    (hn : ∀ z ∈ T, z ≠ 0) (hu : ∀ z ∈ T, Ideal.absNorm (Ideal.span {z}) ≤ M) :
    PrefixSmooth (listPeriod T) M := by
  intro p hp hd
  obtain ⟨z,hz,h⟩ := (hp.dvd_finsetProd_iff (fun x => Ideal.span {x})).mp hd
  exact prefixSmooth_of_norm (mt Ideal.span_singleton_eq_bot.mp (hn z hz))
    (Nat.cast_le.mpr (hu z hz)) p hp h

variable {a : 𝓞 K} {n : ℕ} {α γ : ℝ} (P : Prepared a n α γ)
    (η : ProductIndex K → (𝓞 K)ˣ)

theorem prefix_period_smooth : PrefixSmooth (P.D.period η) (normCap K P.D.m) := by
  refine PrefixSmooth.mul (prefix_list_smooth (P.D.family_ne η)
    (fun x hx => (P.family_range η x hx).2)) ?_
  exact prefix_list_smooth (fun _ hi => P.D.nonzero hi) P.primes

theorem prefix_period_coprime {I : Type} [Fintype I] (p : I → Ideal (𝓞 K))
    (hp : ∀ i, Prime (p i)) (hlarge : ∀ i, normCap K P.D.m < Ideal.absNorm (p i)) :
    IsCoprime (P.D.period η) (⨅ i, p i) := by
  simpa using Ideal.isCoprime_biInf (I := P.D.period η) (J := p) (s := Finset.univ)
    (fun i _ => (prefix_period_smooth P η).across (hp i) (Nat.cast_lt.mpr (hlarge i)))

end SarnakK.OrdinaryLaw
