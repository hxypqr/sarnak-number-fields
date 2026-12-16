module

public import SarnakK.RaisingBridgeAlphabetCost
public import SarnakK.RaisingBridgeVolumes

/-!
# Sampling parameters for every sufficiently late prime window

The list length and information threshold can be chosen uniformly
for every polynomial single-word net and every prime subset meeting
the stated lower cardinality bound. No asymptotic estimate is needed
from the input dictionary other than its covering number.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open OrdinaryLaw Real

set_option maxHeartbeats 1400000 in
theorem table_parameters (e : Coordinates K) (k : ℕ) (M R : ℝ)
    {B c Z J S E H ε η : ℝ}
    (hB : 0 ≤ B) (hc : 0 ≤ c) (hZ : 0 < Z) (hJ : 0 ≤ J)
    (hE : 0 ≤ E) (hH : 0 ≤ H) (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ i : ℕ in atTop, ∀ {h : ℕ} {P : Finset (𝓞 K)} {T : Type} [Fintype T] [Nonempty T]
      {s Y : ℝ}, 0 < h → ((i:ℝ)+1)^7 ≤ h → log h ≤ B*((i:ℝ)+1) →
      Fintype.card T ≤ h^k → P.Nonempty → (∀ p ∈ P, Prime (Ideal.span {p})) →
      P ⊆ annulus K 2 (2^i : ℕ) →
      2/(P.card : ℝ) ≤ J*((i:ℝ)+1)/((2^i : ℕ) : ℝ)^dK →
      ((2^i : ℕ) : ℝ)^(2*dK+1) ≤ Y → 0 ≤ s → s ≤ S →
      ∃ (m : ℕ) (θ B₀ : ℝ), 0 < m ∧ 0 < θ ∧
        32 * log (4 * (cube e h).card) ≤ (m : ℝ) * η^2 ∧ H ≤ B₀ ∧
        (∀ d : ↥P, OrdinaryLaw.mass d.val * H ≤ B₀) ∧
        samplingBudget s (E/Y) B₀ H R
          ((4*((2^i : ℕ) : ℝ)/h)^dK+c) (2^dK+c) Z (2/(P.card : ℝ)) θ
          (∑ d : ↥P, primeWeight P d.val * tableCost e h M (Fin m → T) d) P.card ε := by
  obtain ⟨l,hl,hlen⟩ := list_length e hB hη
  obtain ⟨F,hF,hcost⟩ := table_cost_bound e M k l hB
  have hd : 0 < dK := Module.finrank_pos
  have ht : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hsamp := sampling_balance (C := 2^dK+c) (S := S) (T := 4^dK+c)
    (K := E*S*(2^dK*H)^2) (by positivity) hZ hJ (by positivity) hF.le he H R
  filter_upwards [dyadic_dominates 7,ht.eventually hsamp] with i hn hsamp'
  intro h P T _ _ s Y hh hh' hlog hT hne hp hsub hcard hY hs hs'
  let x := (i:ℝ)+1
  let n := ((2^i : ℕ) : ℝ)
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hn' : 1 ≤ n := (one_le_pow₀ hx).trans hn
  have hn₀ : 0 < n := zero_lt_one.trans_le hn'
  have hN : x^7 ≤ n^dK := hn.trans (le_self_pow₀ hn' hd.ne')
  have hx' := zero_lt_one.trans_le hx
  refine ⟨l*(i+1),x^4/n^dK,(2*n)^dK*H,by positivity,by positivity,hlen i h hh hlog,?_,?_,?_⟩
  · exact le_mul_of_one_le_left hH (one_le_pow₀ (by linarith only [hn'] : 1 ≤ 2*n))
  · intro d
    exact mul_le_mul_of_nonneg_right (annular_mass (by norm_num) hn₀ (hsub d.property)).2 hH
  exact hsamp' hN (by positivity) (overlap_at_scale hd hx hn hh' hc)
    (hcost hh hlog hT hne hp hsub) (by positivity) hcard hs hs'
    (variation_at_scale hx hn hY hE hs hs')

end SarnakK.PrimeTransfer
