module

public import SarnakK.PrefixBridgeShape
public import SarnakK.PrefixBridgeMargins

/-!
# Extracting a prescribed subwindow of a nominal entropy state

The two scale comparisons account for rounding and hold for both
the prefix and the terminal product. Region containment and site
coverage use the same inverse estimate for the nominal multiplier.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter NumberField MeasureTheory Metric Hecke PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {P : BallSupply K}
local notation "dK" => Module.finrank ℚ K
local notation "E" => (Fin (Module.finrank ℚ K) → ℝ)

structure PrefixSubwindow (L : UpperBox e Ω R U P)
    (A : EntropyWindow e R U) (C D r₀ X b : ℝ) (k : ℕ) : Prop where
  region : closedBall (0 : E) (L.B*k) ⊆ A.region
  sites : ∀ x : 𝓞 K, ‖rawTime e x‖ ≤ b → ∃ i, A.site i = x
  mass : A.law.real Set.univ ≤
    prefixTimeCost dK L.B r₀ * (L.law k : Measure (TimedOrbit K)).real Set.univ
  count : (Fintype.card A.V : ℝ) ≤ prefixSiteCost dK C D * X

variable (L : UpperBox e Ω R U P) {A : EntropyWindow e R U}
    {C T r₀ W Y : ℝ} (Z : PrefixWindow e A C T r₀ W Y)
    {D J y b : ℝ} {k q : ℕ}

include Z in
set_option maxHeartbeats 1400000 in
theorem PrefixWindow.subwindow (hR : Tendsto R (U : Filter ℕ) atTop)
    (hT : 0 < T) (hW : 4 ≤ W) (hC : 0 < C) (hD : 0 < D) (hJ : 1 ≤ J)
    (hr : 2 * C * L.B * D * J ≤ r₀)
    (hy : y ≤ Y) (hY : Y ≤ 2*y)
    (hk : 0 < k) (hk₁ : 3/4*T^dK*y ≤ (k : ℝ)^dK)
    (hk₂ : (k : ℝ)^dK ≤ D^dK * (J * (T^dK*y)))
    (hb : b ≤ D*q) (hq : (q : ℝ)^dK ≤ 2^dK * (prefixSites dK C D W * y)) :
    PrefixSubwindow L A C D r₀ (prefixSites dK C D W * y) b k := by
  obtain ⟨ρ,hρ,h₁,_,hi⟩ := Z.balanced
  have he := h₁.trans Z.norm
  have hn := (show 0 < ρ^dK by positivity).trans_eq he
  have hy' : 0 ≤ y := by linarith only [hn,hY]
  have hw : 0 < W := by linarith
  have hm : 0 < prefixMargin C D := by unfold prefixMargin; positivity
  have hs : 0 < prefixSites dK C D W := by unfold prefixSites; positivity
  have hr₀ : 0 < r₀ := by
    have := L.pos
    exact lt_of_lt_of_le (by positivity) hr
  refine ⟨Z.region hC hρ hi ?_,Z.sites hC hρ hi ?_,?_,?_⟩
  · refine prefix_time_margin (show 0 < dK from Module.finrank_pos) L.pos hT hC hD
      (Nat.cast_nonneg k) hρ hJ hr Z.radius.1 ?_
    rw [he]
    exact hk₂.trans (by gcongr)
  · refine (mul_le_mul_of_nonneg_left hb hC.le).trans
      (prefix_site_margin (show 0 < dK from Module.finrank_pos) hC hD hW Z.width.1 (Nat.cast_nonneg q) hρ ?_)
    rw [he]
    exact hq.trans (by gcongr)
  · rw [Z.shape.mass hR,L.mass hR hk,Z.norm]
    exact (mul_le_mul_of_nonneg_right hY (by have := Z.shape.positive; positivity)).trans
      (prefix_slice_time_cost L.pos hT hr₀ Z.shape.positive hy' Z.radius.2 hk₁)
  · rw [Z.shape.card,Nat.cast_mul,Nat.cast_pow,Z.norm]
    push_cast
    exact (mul_le_mul_of_nonneg_right hY (by positivity)).trans
      (prefix_slice_site_cost hC hD (by linarith only [hW]) hy' (Nat.cast_nonneg _) Z.width.2)

end SarnakK.OrdinaryLaw
