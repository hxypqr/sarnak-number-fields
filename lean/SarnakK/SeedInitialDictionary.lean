module

public import SarnakK.SeedStart
public import SarnakK.SeedErrorBudget
public import SarnakK.SeedObservation

/-!
# An initial dictionary from prime supply alone

First fix the bounded time window and the finite prediction. Clear the
fractional shifts once. At every sufficiently large dyadic order, the
balanced product family then gives one word, with simultaneous loss,
weight cap, and entropy bounds on the same actual window.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

open OrdinaryLaw PrimeTransfer Metric MeasureTheory Hecke

variable {K : Type} [Field K] [NumberField K] {T : ℕ → ℝ} {U : Ultrafilter ℕ}

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem initial_dictionary (A : BallSupply K) (e : Coordinates K)
    (hT : Tendsto T (U : Filter ℕ) atTop) {Z ε : ℝ} (hZ : 1 ≤ Z) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ s : Start e T U n Z ε, c*(n:ℝ)^2 ≤ s.g := by
  obtain ⟨C,hC,hbal⟩ := balanced_families e
  obtain ⟨D,hD,hpack⟩ := packing_supply e
  let Ψ := closedBall (0 : Fin (Module.finrank ℚ K) → ℝ) (2*C*Z)
  have hΨ : Bornology.IsBounded Ψ := isBounded_closedBall
  obtain ⟨ν,hν,_⟩ := timed_limit e Ψ hΨ T U hT
  obtain ⟨J,p,g,hJ,_,hm,hb,hfit⟩ :=
    finite_seed_approximation (ν : Measure (TimedOrbit K)) _ (fitTolerance_pos K hε)
  obtain ⟨a,ha,u,hu⟩ := query_denominator J
  obtain ⟨L,hL,hradius⟩ := query_radius e ha u
  obtain ⟨α,γ,hα,hg,hp⟩ := prepared_supply A
  let R := 10*J.card+2
  refine ⟨slope α R,slope_pos hα R,?_⟩
  filter_upwards [hp a ha,ready_eventually a p J.card R hα γ D (4*C*L),
    lower_upper_small a R hα hg (tailTolerance_pos J.card hε),
    dyadic_order_tendsto.eventually hpack] with n hprod h herr hpacking
  obtain ⟨P⟩ := hprod
  obtain ⟨η,hη⟩ := hbal P
  obtain ⟨W,hw⟩ := initial_shape e hT (zero_lt_one.trans_le hZ) P.D.m
  have ht : 4*C*L ≤ (radius P.D.m:ℝ) := by rw [P.order]; exact h.shifts
  have hv := hη.queries hw u hL ht hradius
  rw [← P.order] at hpacking
  obtain ⟨h₁,h₂⟩ := hpacking hw
  obtain ⟨b,hb₁,w,hw₁⟩ := P.word_at_rate hg hD h le_rfl η hw hT hν hΨ
    (hη.lower_window hC hw) u hu hv hm hb
    (fun j hj hj₀ => hJ (hj₀ ▸ hj)) hfit.le h₁ h₂
  obtain ⟨hl,hh,hi⟩ := herr P h.choice
  obtain ⟨hlo,hhi⟩ := P.rate_bounds h.choice
  refine ⟨⟨a,α,γ,P,P.cut hg h.choice,η,W,b,seedRate P.D.m (deviation R α n),
    hw,hb₁,P.cap_small hg h.choice (P.to_order h.cap),hhi,
    (add_le_add hl hh).trans (tailTolerance_pair J.card hε),w,?_⟩,hlo⟩
  exact hw₁.trans (hw.total_error hT hZ hε hl hi)

end SarnakK.Seed
