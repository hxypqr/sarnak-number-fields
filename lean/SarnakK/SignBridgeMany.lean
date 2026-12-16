module

public import SarnakK.SignBridgePrepare
public import SarnakK.RaisingBridgeCosts

/-!
# Finite budgets for paired sign descent

The number of cuts and the width are fixed by the number of returns.
All sampling and harmonic bounds may be chosen separately on each
step. A common multiplier controls both return costs.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {L a b c : ℝ}

def Ready (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (U : BallSupply K)
    (k m i h g : ℕ) (L a Y b c ε : ℝ) : Prop :=
  ∀ j < m, Nonempty (Prepared e S U (returnCuts K k j) i h g (returnWidth L a j) a Y
    (residualCost c b j) c ε)

theorem prepare_many (model : CutModel e S) (apx : BandApproximation e S)
    (U : BallSupply K) (hL : 1 < L) (ha : 1 < a) (ha₂ : a ≤ 2)
    (hn : ∀ n, U.T n ⊆ annulus K a n) (m : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (k : ℕ) {b ε : ℝ}, 0 < b → 0 < ε →
      ∀ᶠ i : ℕ in atTop, ∀ h g : ℕ, PairScale i h g →
        ∀ᶠ Y : ℝ in atTop, Ready e S U k m i h g L a Y b c ε := by
  choose c₀ hc₀ hs using fun j => prepare_step model apx U (returnWidth_large hL ha j) ha ha₂ hn
  obtain ⟨c,_,hc,_,hh⟩ := finite_return_costs c₀ (fun _ => 1) hc₀ (fun _ => zero_lt_one) m
  refine ⟨c,hc,?_⟩
  intro k b ε hb he
  have ht : ∀ᶠ i : ℕ in atTop, ∀ j ∈ Finset.range m, ∀ h g : ℕ, PairScale i h g →
      ∀ᶠ Y : ℝ in atTop, Nonempty (Prepared e S U (returnCuts K k j) i h g
        (returnWidth L a j) a Y (residualCost c b j) c ε) := by
    refine (eventually_all_finset _).mpr ?_
    intro j hj
    exact hs j (returnCuts K k j) (by unfold residualCost; positivity)
      (hh j (Finset.mem_range.mp hj)).1 he
  filter_upwards [ht] with i hi h g hg
  simpa only [Ready,Finset.mem_range] using
    (eventually_all_finset (Finset.range m)).mpr (fun j hj => hi j hj h g hg)

theorem paired_cost (b c : ℝ) (j : ℕ) :
    residualCost c b j + c*(c*residualCost c b j) = residualCost c b (j+1) := by
  rw [residualCost,residualCost,pow_succ]
  ring

theorem paired_budget (hc : 1 ≤ c) (hb : 0 < b) {j m : ℕ} (hj : j < m) :
    c*residualCost c b j ≤ c*(c*residualCost c b j) ∧
      c*(c*residualCost c b j) ≤ residualCost c b m := by
  have h : 0 < residualCost c b j := by unfold residualCost; positivity
  have h₁ := zero_lt_one.trans_le hc
  refine ⟨le_mul_of_one_le_left (by positivity) hc,?_⟩
  have he := residual_mono (c := c) hb.le hj
  rw [← paired_cost] at he
  exact (le_add_of_nonneg_left h.le).trans he

end SarnakK.WeightedDescent.Harmonic
