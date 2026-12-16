module

public import SarnakK.SeedBillStart
public import SarnakK.LawEntropyBlock
public import SarnakK.LawEntropyPowers
public import SarnakK.PrefixBridgePeriod

/-!
# Separation from the seed period at every entropy layer
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

open OrdinaryLaw Hecke OrdinaryLaw.EntropyGrid OrdinaryLaw.EntropyScale
variable {K : Type} [Field K] [NumberField K]
    {e : Coordinates K} {T : ℕ → ℝ} {U : Ultrafilter ℕ}
    {n : ℕ} {Z ε : ℝ} (s : Start e T U n Z ε)
    {A : BallSupply K} {C L : ℕ} {P : Source A} {G : Mesh K C L} {u : ℝ}
    (B : Chain P G u)

theorem Start.first_budget (h : B.first = initial n)
    (hq : 1 + Real.log (2 * (Ideal.absNorm (s.P.D.period s.η) : ℝ)) ≤
        (normCap K s.P.D.m:ℝ)^3) :
    1 + Real.log (2 * (Ideal.absNorm (s.P.D.period s.η) : ℝ)) ≤ B.bill 0 := by
  apply hq.trans
  rw [Chain.bill,zero_mul,Chain.start,h,initial,← s.P.order,normCap,
    ← Nat.cast_pow,← pow_mul]
  apply (scale_strict K).monotone
  have hm : 1 ≤ s.P.D.m^5 := one_le_pow₀ (show 1 ≤ s.P.D.m from le_trans (by decide) s.P.valid)
  omega

theorem Start.layer_coprime (h : B.first = initial n) (j : ℕ) :
    ∀ l, IsCoprime (s.P.D.period s.η) ((B.layer j).ideals l) := by
  intro l
  have hq : (normCap K s.P.D.m:ℝ) ≤ scale K (B.first/8) := by
    rw [h,initial,← s.P.order]
    apply (scale_strict K).monotone
    have hm : 1 ≤ s.P.D.m^5 := one_le_pow₀ (show 1 ≤ s.P.D.m from le_trans (by decide) s.P.valid)
    omega
  exact (prefix_period_smooth s.P s.η).across
    (Ideal.prime_of_isPrime ((B.layer j).ne l) (B.block_prime (j*width u) (width u) l))
    (hq.trans_lt (B.block_large (j*width u) (width u) l))

end SarnakK.Seed
