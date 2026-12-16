module

public import SarnakK.RaisingBridgeReturns

/-!
# Common cost and energy bounds for all return layers

The cost is chosen before the target accuracy, the initial number of
cuts and the dyadic scales. Each of the finitely many local assertions
then holds beyond a common dyadic index.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

theorem finite_return_costs (c₀ R : ℕ → ℝ) (hc₀ : ∀ j, 1 ≤ c₀ j)
    (hR : ∀ j, 0 < R j) (m : ℕ) :
    ∃ c G : ℝ, 1 ≤ c ∧ 0 ≤ G ∧
      ∀ j < m, c₀ j ≤ c ∧ c*residualCost c 1 j*R j ≤ G := by
  let I := Finset.range m
  let c := 1 + ∑ j ∈ I, c₀ j
  have hp (j : ℕ) (_ : j ∈ I) : 0 ≤ c₀ j := zero_le_one.trans (hc₀ j)
  have hc : 1 ≤ c := le_add_of_nonneg_right (Finset.sum_nonneg hp)
  let f (j : ℕ) := c*residualCost c 1 j*R j
  have hf (j : ℕ) (_ : j ∈ I) : 0 ≤ f j := by
    have h := zero_le_one.trans hc
    have h' := hR j
    unfold f residualCost
    positivity
  refine ⟨c,∑ j ∈ I, f j,hc,Finset.sum_nonneg hf,?_⟩
  intro j hj
  have hj' : j ∈ I := Finset.mem_range.mpr hj
  exact ⟨(Finset.single_le_sum hp hj').trans (le_add_of_nonneg_left zero_le_one),
    Finset.single_le_sum hf hj'⟩

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)}

set_option maxHeartbeats 1100000 in
theorem CutModel.layers (model : CutModel e S) (apx : ShortCutApproximation e S)
    (H : BallSupply K) {L L' a : ℝ} (hL : 1 < L) (ha : 1 < a) (ha₂ : a ≤ 2)
    (hn : ∀ n, H.T n ⊆ annulus K a n) (m : ℕ) (hw : returnWidth L a m ≤ L') :
    ∃ c G : ℝ, 1 ≤ c ∧ 0 ≤ G ∧ ∀ (k : ℕ) {ε : ℝ}, 0 < ε →
      ∀ᶠ i : ℕ in atTop, ∀ {h ℓ : ℕ} {Y : ℝ}, ShortScale K i h Y → ℓ ≤ i →
      H.LayerPass (cutMesh e S k L Y h) (cutMesh e S (returnCuts K k m) L' Y h)
        (cutMesh e S (returnCuts K k m) L' Y (2^ℓ*h)) i ℓ m c G ε := by
  choose c₀ R hc₀ hR hr using fun j =>
    model.short_return apx H (returnWidth_large hL ha j) ha ha₂ hn
  obtain ⟨c,G,hc,hG,hb⟩ := finite_return_costs c₀ R hc₀ hR m
  refine ⟨c,G,hc,hG,?_⟩
  intro k ε he
  have hs : ∀ᶠ i : ℕ in atTop, ∀ j ∈ Finset.range m, ∀ {h : ℕ} {Y : ℝ},
      ShortScale K i h Y →
        ShortReturn e S H (returnCuts K k j) i h (returnWidth L a j) a Y
          (residualCost c 1 j) c G ε := by
    refine (eventually_all_finset _).mpr ?_
    intro j hj
    obtain ⟨h₁,h₂⟩ := hb j (Finset.mem_range.mp hj)
    exact hr j (returnCuts K k j) (by unfold residualCost; positivity) h₁ h₂ he
  filter_upwards [hs] with i hi
  intro h ℓ Y s hℓ
  have hy := (Real.exp_pos _).trans_le s.large
  have hh : 0 < h := lt_of_lt_of_le (by positivity) s.lower
  exact layer_pass_of_returns hL ha hw hy hh hℓ fun j hj => hi j (Finset.mem_range.mpr hj) s

end SarnakK.PrimeTransfer
