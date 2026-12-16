module

public import SarnakK.SignBridgeMany
public import SarnakK.RowSignDyadic

/-!
# Simultaneous validity over candidate prime bands

For each top scale only a finite number of bands are considered.
Their lower sides are determined by the factorization, so the
sampling threshold can be chosen before the final Gram selection.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

theorem pair_scale {D P i : ℕ} (r : DyadicPair D P i) : PairScale i (paddedSide P) r.small := by
  have h₁ : bandIndex P ≤ i := by have := r.start; omega
  have h₂ : Nat.log 2 P + 1 ≤ (bandIndex P+1)^2 := Nat.lt_succ_sqrt' _
  refine ⟨r.pos,r.eq,⟨_,rfl⟩,Nat.pow_le_pow_right (by decide)
    (h₂.trans (Nat.pow_le_pow_left (Nat.add_le_add_right h₁ 1) 2)),
    ?_,r.j,r.le,r.power,r.fits,r.log⟩
  rw [r.eq]
  exact Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (Nat.add_le_add_right r.le 1) 7).trans
      (by exact_mod_cast r.small_fits))

theorem pair_unique {D P i : ℕ} (r t : DyadicPair D P i) : r.small = t.small :=
  Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^i) (r.eq.symm.trans t.eq)

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {L a : ℝ}

theorem prepare_all (model : CutModel e S) (apx : BandApproximation e S)
    (U : BallSupply K) (hL : 1 < L) (ha : 1 < a) (ha₂ : a ≤ 2)
    (hn : ∀ n, U.T n ⊆ annulus K a n) (m : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (D k : ℕ) {b ε : ℝ}, 0 < b → 0 < ε →
      ∀ᶠ P : ℕ in atTop, ∀ᶠ Y : ℝ in atTop,
        ∀ i : ↥(candidateRange D P), ∀ r : DyadicPair D P i.val,
          Ready e S U k m i.val (paddedSide P) r.small L a Y b c ε := by
  obtain ⟨c,hc,hs⟩ := prepare_many model apx U hL ha ha₂ hn m
  refine ⟨c,hc,?_⟩
  intro D k b ε hb he
  obtain ⟨i₀,hi₀⟩ := eventually_atTop.mp (hs k hb he)
  filter_upwards [bandIndex_large.eventually (eventually_ge_atTop i₀)] with P hp
  refine eventually_all.mpr ?_
  intro i
  by_cases ht : Nonempty (DyadicPair D P i.val)
  · obtain ⟨t⟩ := ht
    have hi : i₀ ≤ i.val := by have := t.start; omega
    filter_upwards [hi₀ _ hi _ _ (pair_scale t)] with Y hy r
    rwa [pair_unique r t]
  exact Eventually.of_forall fun _ r => False.elim (ht ⟨r⟩)

end SarnakK.WeightedDescent.Harmonic
