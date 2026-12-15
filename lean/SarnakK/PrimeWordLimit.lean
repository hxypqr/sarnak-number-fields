module

public import SarnakK.LatticeMajorant
public import SarnakK.AveragedReplacement
public import SarnakK.PrimeMass

/-!
# Averaged prime correlations of Gowers-small words

The coefficient on the vertical variable can be chosen after seeing all
the words and can vanish on any subset, including proper prime powers.
Only its pointwise domination on the prime box matters.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter MeasureTheory Topology
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {ι : Type}

def latticeCorrelation (s : Finset ι) (a : ι → 𝓞 K) (H : ℕ)
    (A B : Finset (𝓞 K)) (b : 𝓞 K → ℂ) (W : ι → 𝓞 K → ℂ) : ℂ :=
  (∑ y ∈ A, b y * ∑ x ∈ B, ∏ k ∈ s, W k (x + a k * y)) /
    ((H : ℂ) ^ Module.finrank ℚ K) ^ 2

theorem prime_word_limit (e : Coordinates K) (s : Finset ι) (hs : 2 ≤ s.card)
    (j : ι) (hj : j ∈ s) (a : ι → 𝓞 K) (ha : a j = 0) (hinj : Set.InjOn a ↑s)
    (A : ℝ → Finset (𝓞 K)) (hk : PrimeMixedInput K A s.card)
    {α : Type} {l : Filter α} {Y : α → Type} [∀ n, MeasurableSpace (Y n)]
    (μ : ∀ n, Measure (Y n)) [∀ n, IsProbabilityMeasure (μ n)]
    {r : α → ℝ} (hr : Tendsto r l atTop) (H : α → ℕ) (B : α → Finset (𝓞 K))
    (hbox : ∀ᶠ n in l, 0 < H n ∧ (∀ y ∈ A (r n), ∀ i, (e y i).natAbs < H n) ∧
      (∀ x ∈ B n, ∀ i, (e x i).natAbs < H n))
    (b : ∀ n, Y n → 𝓞 K → ℂ) (W : ∀ n, Y n → ι → 𝓞 K → ℂ)
    (f : ∀ n, Y n → 𝓞 K → ℝ) (m : ℕ) (hm : s.card ≤ m+2)
    (hdata : ∀ᶠ n in l, ∀ᵐ z ∂μ n,
      (∀ y ∈ A (r n), ‖b n z y‖ ≤ principalMangoldt y) ∧
      (∀ k ∈ s, ∀ x, ‖W n z k x‖ ≤ 1) ∧
      ∃ ξ : 𝓞 K → ℂ, (∀ x y, ξ (x+y) = ξ x * ξ y) ∧ (∀ x, ‖ξ x‖ = 1) ∧
        W n z j = fun x => ξ x * (f n z x : ℂ))
    (hZ : ∀ᶠ n in l, Integrable
      (fun z => latticeCorrelation s a (H n) (A (r n)) (B n) (b n z) (W n z)) (μ n))
    (hU : ∀ᶠ n in l, Integrable (fun z => boxUniformity (B n) (m+2) (f n z)) (μ n))
    (hw : Tendsto (fun n => ∫ z, boxUniformity (B n) (m+2) (f n z) ∂μ n) l (𝓝 0)) :
    Tendsto (fun n => ∫ z,
      ‖latticeCorrelation s a (H n) (A (r n)) (B n) (b n z) (W n z)‖ ∂μ n) l (𝓝 0) := by
  obtain ⟨L, hL, hcomp⟩ := prime_lattice_majorant e s hs j hj a ha hinj
  obtain ⟨D, hD, hmass⟩ := prime_mass_bound e A hs hk
  refine averaged_replacement_limit μ _ _ hZ hU hw _
    (primeModel_regular K A s.card hs hk) hr (mul_pos hL hD) ?_
  intro w
  obtain ⟨C, hC, hc⟩ := primeModel_bounded K w
  refine ⟨C, hC, ?_⟩
  filter_upwards [hr.eventually hmass, hdata, hbox] with n hn hdata' hboxes
  obtain ⟨hH, hA, hB⟩ := hboxes
  filter_upwards [hdata'] with z hz
  obtain ⟨hb, hW, ξ, hξ, hξ', hjW⟩ := hz
  exact (hcomp (H n) hH _ _ hA hB (W n z) hW (b n z) principalMangoldt
    (primeModel K w) hb C hC (fun y _ => hc y) m hm (f n z) ξ hξ hξ' hjW).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hn _ hH hA) hL.le)
      (add_nonneg (boxUniformity_nonneg _ (by omega) _)
        (mul_nonneg hC.le (boxUniformity_nonneg _ (by omega) _))))

end SarnakK
