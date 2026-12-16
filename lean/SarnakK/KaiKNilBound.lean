module

public import SarnakK.KaiKNilRoom
public import SarnakK.KaiKZeroFree

/-!
# Explicit range for normalized nilsequence tests

A saving which is exponential in a positive power of log N absorbs
the inverse theorem's loss even after normalizing the observable.
The assumed zero-free half-plane excludes every real exception in
a fixed reciprocal-logarithmic strip for all sufficiently large N.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai
open Filter Topology Hecke Hecke.CoordinateInverse NumberField
open scoped Classical

theorem lie_half_room (c B : ℕ) (hB : 0 < B) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
                       let δ := (L^B)⁻¹
                       0 < δ ∧ δ < 1/2 ∧ Lie.cutoff δ ^ c ≤ L^ρ ∧
                         2 * (Lie.cap c δ:ℝ)^2 < Real.exp (L^ρ) := by
  filter_upwards [lie_room c B hB (half_pos hρ),logN_tendsto.eventually
    (rpow_gap (half_lt_self hρ) 3),logN_tendsto.eventually (eventually_ge_atTop 1)]
    with N h hs hL
  let L := Real.log (N:ℝ)
  let δ := (L^B)⁻¹
  change 3 * L^(ρ/2) ≤ L^ρ at hs
  have hp : 1 ≤ L^(ρ/2) := Real.one_le_rpow hL (half_pos hρ).le
  obtain ⟨hd,hd',hc,hm⟩ := h
  change Lie.cutoff δ ^ c ≤ L^(ρ/2) at hc
  change (Lie.cap c δ:ℝ) < Real.exp (L^(ρ/2)) at hm
  refine ⟨hd,hd',hc.trans (by linarith only [hs,hp]),?_⟩
  calc
    2 * (Lie.cap c δ:ℝ)^2 < 2 * Real.exp (L^(ρ/2))^2 := by
      gcongr
    _ ≤ Real.exp 1 * Real.exp (L^(ρ/2))^2 := by
      gcongr
      linarith [Real.add_one_le_exp 1]
    _ ≤ Real.exp (L^ρ) := by
      rw [sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      linarith only [hs,hp]

/-- This larger class of possible exceptional zeros even allows
arbitrary unitary characters and imposes no conductor restriction. -/
def ExceptionalZero (K : Type) [Field K] [NumberField K] (Q c : ℝ) : Prop :=
  ∃ χ : HeckeCharacter K, ∃ (f : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ IsPreconnected U ∧
    (2:ℂ) ∈ U ∧ AnalyticOnNhd ℂ f U ∧
    (∀ᶠ z in 𝓝 (2:ℂ), HasSum (idealTerm χ z) (f z)) ∧
    ∃ β : ℝ, 1 - c / Real.log Q < β ∧ (β:ℂ) ∈ U ∧ f β = 0

variable {K : Type} [Field K] [NumberField K]

theorem not_exceptional (h : Hypothesis K) {Q c : ℝ}
    (hQ : c / Real.log Q ≤ 1/8) : ¬ ExceptionalZero K Q c := by
  rintro ⟨χ,f,U,hU,hc,ht,hf,hs,β,hβ,hu,hz⟩
  exact h.zeroFree χ f U hU hc ht hf hs β hu
    (by rw [Complex.ofReal_re]; linarith only [hQ,hβ]) hz

theorem no_exception (h : Hypothesis K) (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, ¬ ExceptionalZero K ((cutoff N:ℝ)+1) c := by
  have ht : Tendsto (fun N : ℕ => Real.log ((cutoff N:ℝ)+1)) atTop atTop := by
    refine tendsto_atTop_mono'
      atTop ?_ ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).comp logN_tendsto)
    filter_upwards [cutoff_range] with N hN
    exact ((Real.lt_log_iff_exp_lt (by positivity)).mpr hN.1).le
  have hs : Tendsto (fun N : ℕ => c / Real.log ((cutoff N:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  filter_upwards [(tendsto_order.mp hs).2 (1/8) (by norm_num)] with N hN
  exact not_exceptional h hN.le

end SarnakK.PrimeClasses.Kai
