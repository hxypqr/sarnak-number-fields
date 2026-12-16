module

public import SarnakK.SeedLabels

/-!
# High multiplicity at the centre after fixing a divisor

The number of extra small factors is controlled by its variance,
and the number of extra large factors by its mean. These bounds are
uniform in the actual multiplier that has been fixed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open NumberField Finset
open scoped Classical BigOperators

variable {K α β γ : Type} [Field K] [NumberField K] {T : Ideal (𝓞 K)}
    [Fintype (𝓞 K ⧸ T)] {S : Finset α} {p : α → Ideal (𝓞 K)}
    {L : Finset γ} {q : γ → Ideal (𝓞 K)} {B : Finset β} {d : β → 𝓞 K} {m : ℕ}

set_option maxHeartbeats 1500000 in
theorem LabelData.upper (D : LabelData S p L q B d m) (hT : T ≠ ⊥)
    (ht : ∀ i, T ≤ p i) (hs : ∀ i, T ≤ q i)
    (hp : ∀ i ∈ S, (p i).IsPrime) (hq : ∀ i ∈ L, (q i).IsPrime)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (p i) (p j))
    (hl : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → IsCoprime (q i) (q j))
    {k : β} (hk : k ∈ B) {j N : ℕ} (hN : 0 < N) {t : ℝ} (ht' : 0 < t)
    (hj : (∑ i ∈ S, (Ideal.absNorm (p i) : ℝ)⁻¹) + t ≤ j) :
    (𝔼 x : 𝓞 K ⧸ T, if (((m+j).choose m * (1+N) : ℕ) : ℝ) <
      weakCount T B d (Ideal.Quotient.mk T (d k) * x) then (1:ℝ) else 0) ≤
      (∑ i ∈ S, (Ideal.absNorm (p i) : ℝ)⁻¹) / t^2 +
      (∑ i ∈ L, (Ideal.absNorm (q i) : ℝ)⁻¹) / (N:ℝ) := by
  let Z (x : 𝓞 K ⧸ T) := Ideal.Quotient.mk T (d k) * x
  have h₁ (x) : (primeHits S p ht (Z x)).card ≤ m + (primeHits S p ht x).card := by
    unfold Z
    rw [primeHits_mul ht hp]
    exact (card_union_le _ _).trans_eq (by rw [D.small_size k hk])
  have h₂ (x) : (primeHits L q hs (Z x)).card ≤ 1 + (primeHits L q hs x).card := by
    unfold Z
    rw [primeHits_mul hs hq,D.large_eq k hk]
    exact (card_union_le _ _).trans_eq (by rw [card_singleton])
  have ha := (ideal_hit_law S p ht hT hc).too_many (ideal_hit_law L q hs hT hl) Z
    (fun z => (B.filter fun i => Ideal.Quotient.mk T (d i) ∣ z).card) m
    (D.fibre ht hs) h₁ h₂ hN ht' hj
  simpa only [weakCount_eq_card,Nat.cast_lt] using ha

end SarnakK.Seed
