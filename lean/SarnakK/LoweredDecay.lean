module

public import SarnakK.DyadicGain
public import SarnakK.WindowRecovery

/-!
# A sufficient lower-scale estimate for the arithmetic reduction

The test supplied to the prime average is only required to agree
locally with one translated and cut off test, up to a unit scalar.
The upper estimate for this average is a remaining analytic input.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter NumberField PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]

def LoweredDecay (T : ℕ → Finset (𝓞 K)) (e : Coordinates K)
    (tests : ℕ → Set (𝓞 K → ℂ)) : Prop :=
  ∀ m : ℕ, ∀ L : ℝ, 1 < L → ∀ (H : ℕ → ℕ) (X : ℕ → ℝ),
    Tendsto H atTop atTop → Tendsto X atTop atTop → Subpower H X →
    ∀ ε : ℝ, 0 < ε → ∀ D : ℕ, 1 < D → ∃ k : ℕ, 1 ≤ k ∧
    ∀ᶠ j in atTop, ∀ i : ℕ, 2 ^ (k * i) ≤ H j → H j < 2 ^ (k * D * (D * (i+1))) →
      ∀ F : 𝓞 K → ℂ, (∀ n, ‖F n‖ ≤ 1) → (∀ n ∉ annulus K (2 * L) (X j), F n = 0) →
      LocalPieces e (tests m) (H j) F →
      scalePairing (T (2^i)) F L (X j / ((2^i : ℕ) : ℝ)) < ε

theorem sparse_of_lowered {T : ℕ → Finset (𝓞 K)} {e : Coordinates K}
    {tests : ℕ → Set (𝓞 K → ℂ)} (hg : DyadicGain T) (hu : LoweredDecay T e tests) :
    SparseSeparatedTests e tests := by
  intro m L hL H X hh hx hs ρ hr
  obtain ⟨C,hC,h⟩ := hg e L hL H X hh hx hs ρ hr
  refine ⟨C,hC,fun δ hd => ?_⟩
  obtain ⟨D,hD,hg'⟩ := h δ hd
  have hl := zero_lt_one.trans hL
  obtain ⟨k,hk,hu'⟩ := hu m L hL H X hh hx hs
    (ρ * δ / (8 * L ^ Module.finrank ℚ K)) (by positivity) D hD
  filter_upwards [hg' k hk,hu'] with j hj huj
  intro A hA hsep w hw
  by_contra! hden
  obtain ⟨i,hi,hi',F,hF,hout,hlocal,_,_,hcorr⟩ := hj A hA hsep hden.le (tests m) w hw
  exact (not_lt_of_ge hcorr) (huj i hi hi' F hF hout hlocal)

theorem both_of_lowered_and_windows {W : ℕ → Set (ℤ → ℂ)}
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hs : Hecke.Hypothesis K → ∃ T : ℕ → Finset (𝓞 K), DyadicGain T ∧
      ∀ e : Coordinates K, LoweredDecay T e (pulledTests e W))
    (hw : WindowRealization K W) : Theorem12 K ∧ Theorem11 K := by
  refine both_of_separated_and_windows hi ?_ hw
  intro hK e
  obtain ⟨T,hg,hu⟩ := hs hK
  exact sparse_of_lowered hg (hu e)

end SarnakK
