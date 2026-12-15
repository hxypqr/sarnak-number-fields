module

public import SarnakK.Reduction
public import SarnakK.Mixed
public import SarnakK.Tail
public import SarnakK.Dilation

/-!
# The affine and squarefree part of arithmetic recovery

At fixed order there is no loss in passing from periodically weighted
Liouville shifts to the full mixed assertion. First freeze a finite sieve.
Only afterwards take the large-window limit with the resulting multiplier.
-/

@[expose] public section
namespace SarnakK
open Filter Topology MeasureTheory
open scoped Classical NumberField

variable {K ι : Type} [Field K] [NumberField K]
variable (e : Coordinates K) (Ω : Set (Fin (Module.finrank ℚ K) → ℝ))

def ShiftFamily (s : Finset ι) : Prop :=
  ∀ d : ι → 𝓞 K, Set.InjOn d ↑s → ∀ c : 𝓞 K → ℂ, PeriodicWeight c →
    Tendsto (fun R : ℝ => (∑ n ∈ region e Ω R,
      c n * ((∏ i ∈ s, weight .liouville (n + d i) : ℝ) : ℂ)) /
        ((R ^ Module.finrank ℚ K : ℝ) : ℂ)) atTop (𝓝 0)

theorem mixed_of_shifts (hΩ : Bornology.IsBounded Ω)
    (s : Finset ι) (hs : s.Nonempty) (hshift : ShiftFamily e Ω s)
    (a b : ι → 𝓞 K) (ha : ∀ i ∈ s, a i ≠ 0)
    (hdet : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * b j ≠ a j * b i)
    (c : 𝓞 K → ℂ) (hc : PeriodicWeight c) (w : ι → Weight) :
    Tendsto (fun R : ℝ =>
      (∑ n ∈ region e Ω R, c n * ((∏ i ∈ s, weight (w i) (a i * n + b i) : ℝ) : ℂ)) /
        ((R ^ Module.finrank ℚ K : ℝ) : ℂ)) atTop (𝓝 0) := by
  let V (R : ℝ) := R ^ Module.finrank ℚ K
  obtain ⟨M, hM, hb⟩ := hc.bounded
  have hk : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (4 * M * s.card)
  have hδ : 0 < δ := by unfold δ; positivity
  have hp : ∀ᶠ P : Finset (Ideal (𝓞 K)) in atTop, ∀ i ∈ s, ∀ᶠ R : ℝ in atTop,
      (((region e Ω R).filter (fun n => largeSquare P (a i * n + b i))).card : ℝ)
        ≤ δ * V R := by
    apply (eventually_all_finset s).mpr
    exact fun i hi => square_tail e Ω hΩ (a i) (b i) (ha i hi) δ hδ
  obtain ⟨P, hP⟩ := hp.exists
  have htail := (eventually_all_finset s).mpr hP
  have hmain := liouville_affine_of_shifts e Ω hΩ s a b ha hdet
    (sievedMultiplier s a b c w P) (sievedMultiplier_periodic s a b c hc w P) hshift
  filter_upwards [htail, Metric.tendsto_nhds.mp hmain (ε / 2) (half_pos hε),
    eventually_gt_atTop (0 : ℝ)] with R ht hsmall hR
  let F := region e Ω R
  let A := ∑ n ∈ F, mixedTerm s a b c w n
  let B := ∑ n ∈ F, sievedTerm s a b c w P n
  have hV : 0 < V R := pow_pos hR _
  have hdiff : ‖A / (V R : ℂ) - B / (V R : ℂ)‖ ≤ ε / 2 := by
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hV, div_le_iff₀ hV]
    refine (mixed_error F s a b c hM hb w P ht).trans_eq ?_
    unfold δ
    field_simp
    <;> ring
  rw [dist_zero_right] at hsmall ⊢
  change ‖A / (V R : ℂ)‖ < ε
  change ‖B / (V R : ℂ)‖ < ε / 2 at hsmall
  have h := norm_add_le (A / (V R : ℂ) - B / (V R : ℂ)) (B / (V R : ℂ))
  rw [sub_add_cancel] at h
  linarith only [h, hdiff, hsmall]

/-- This is an exact reduction at fixed r. The bound r+1 is unchanged. -/
def ShiftRecovery (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (e : Coordinates K) (r : ℕ), 2 ≤ r →
    (∀ L : ℝ, 1 < L →
      Tendsto (fun h => limsup (localAverage e r L h) atTop) atTop (𝓝 0)) →
    ∀ Ω : Set (Fin (Module.finrank ℚ K) → ℝ), Bornology.IsBounded Ω →
      volume (frontier Ω) = 0 →
    ∀ {ι : Type} (s : Finset ι), s.Nonempty → s.card ≤ r + 1 → ShiftFamily e Ω s

theorem recovery_iff_shift : RecoveryTarget K ↔ ShiftRecovery K := by
  constructor
  · intro h E r hr hu U hU hf ι s hs hk d hd c hc
    have he := h E r hr hu U hU hf s hs hk (fun _ => 1) d (fun _ _ => one_ne_zero)
      (fun i hi j hj hij => by
        simp only [one_mul]
        exact fun heq => hij (hd hi hj heq.symm)) c hc (fun _ => .liouville)
    simpa only [one_mul] using he
  · intro h E r hr hu U hU hf ι s hs hk
    exact mixed_of_shifts E U hU s hs (h E r hr hu U hU hf s hs hk)

end SarnakK
