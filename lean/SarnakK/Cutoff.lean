module

public import SarnakK.Core
public import SarnakK.AnnulusTail
public import SarnakK.PrimeTransfer

/-!
# Removing the archimedean cutoff in ordinary recovery

Only the observable on a compact annulus needs to be controlled. On that
annulus the factor N(n)/R^D exactly compensates the harmonic sampling.
Then let the inner radius shrink and the outer radius grow.
-/

@[expose] public section
namespace SarnakK
open Filter Topology MeasureTheory
open scoped Classical NumberField

variable {K ι : Type} [Field K] [NumberField K]
variable (e : Coordinates K) (Ω : Set (Fin (Module.finrank ℚ K) → ℝ))

noncomputable def harmonicSlice (L R : ℝ) (u : 𝓞 K → ℂ) : ℂ :=
  ∑ n ∈ region e Ω R ∩ annulus K L R,
    u n * (PrimeTransfer.normN n / ((R ^ Module.finrank ℚ K : ℝ) : ℂ)) /
      PrimeTransfer.normN n

theorem harmonicSlice_eq {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (u : 𝓞 K → ℂ) :
    harmonicSlice e Ω L R u = (∑ n ∈ region e Ω R ∩ annulus K L R, u n) /
      ((R ^ Module.finrank ℚ K : ℝ) : ℂ) := by
  rw [harmonicSlice, Finset.sum_div]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hne : n ≠ 0 := by
    intro hz
    let φ : K →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
    have hφ := ((mem_annulus.mp (Finset.mem_inter.mp hn).2) φ).1
    simp [hz] at hφ
    exact (div_pos hR hL).not_ge hφ
  have hnorm : PrimeTransfer.normN n ≠ 0 := by
    rw [PrimeTransfer.normN, Ne, Nat.cast_eq_zero, Ideal.absNorm_eq_zero_iff,
      Ideal.span_singleton_eq_bot]
    exact hne
  rw [← mul_div_assoc, div_right_comm, mul_div_cancel_right₀ _ hnorm]

theorem ordinary_of_harmonicSlices (hΩ : Bornology.IsBounded Ω) (u : 𝓞 K → ℂ)
    {M : ℝ} (hM : 0 < M) (hu : ∀ n, ‖u n‖ ≤ M)
    (h : ∀ᶠ L : ℝ in atTop, Tendsto (fun R => harmonicSlice e Ω L R u) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ => (∑ n ∈ region e Ω R, u n) /
      ((R ^ Module.finrank ℚ K : ℝ) : ℂ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 2 / M
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨L, htail, hmain, hL⟩ := ((annulus_tail e Ω hΩ δ hδ).and
    (h.and (eventually_gt_atTop (0 : ℝ)))).exists
  filter_upwards [htail, Metric.tendsto_nhds.mp hmain (ε / 2) (half_pos hε),
    eventually_gt_atTop (0 : ℝ)] with R ht hs hR
  rw [dist_zero_right, harmonicSlice_eq e Ω hL hR] at hs
  let S := region e Ω R
  let A := annulus K L R
  let V := R ^ Module.finrank ℚ K
  have hV : 0 < V := pow_pos hR _
  have hb : ‖(∑ n ∈ S \ A, u n) / (V : ℂ)‖ ≤ ε / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV, div_le_iff₀ hV]
    calc
      _ ≤ ∑ n ∈ S \ A, ‖u n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ S \ A, M := Finset.sum_le_sum fun n _ => hu n
      _ = ((S \ A).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ δ * V * M := mul_le_mul_of_nonneg_right ht hM.le
      _ = ε / 2 * V := by unfold δ; field_simp
  have he : ∑ n ∈ S, u n = (∑ n ∈ S \ A, u n) + ∑ n ∈ S ∩ A, u n := by
    have hsub : S ∩ A ⊆ S := Finset.inter_subset_left
    have hsd : S \ (S ∩ A) = S \ A := by
      ext n
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [← hsd, Finset.sum_sdiff hsub]
  rw [dist_zero_right]
  change ‖(∑ n ∈ S, u n) / (V : ℂ)‖ < ε
  rw [he, add_div]
  exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hb hs).trans_eq (add_halves ε))

/-- Fixed-order recovery is sufficient on the compact archimedean slices.
Only Liouville factors with distinct integral shifts remain. -/
def SlicedRecovery (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (E : Coordinates K) (r : ℕ), 2 ≤ r →
    (∀ L : ℝ, 1 < L →
      Tendsto (fun h => limsup (localAverage E r L h) atTop) atTop (𝓝 0)) →
    ∀ U : Set (Fin (Module.finrank ℚ K) → ℝ), Bornology.IsBounded U →
      volume (frontier U) = 0 →
    ∀ {α : Type} (s : Finset α), s.Nonempty → s.card ≤ r + 1 →
    ∀ d : α → 𝓞 K, Set.InjOn d ↑s → ∀ c : 𝓞 K → ℂ, PeriodicWeight c →
    ∀ᶠ L : ℝ in atTop, Tendsto (fun R => harmonicSlice E U L R
      (fun n => c n * ((∏ i ∈ s, weight .liouville (n + d i) : ℝ) : ℂ))) atTop (𝓝 0)

theorem recovery_of_sliced (h : SlicedRecovery K) : RecoveryTarget K := by
  apply recovery_iff_shift.mpr
  intro E r hr hu U hU hb α s hs hcard d hd c hc
  obtain ⟨M, hM, hbound⟩ := hc.bounded
  refine ordinary_of_harmonicSlices E U hU _ hM ?_ (h E r hr hu U hU hb s hs hcard d hd c hc)
  intro n
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
    (fun _ _ => abs_nonneg _) (fun _ _ => abs_weight_le_one _ _))).trans (hbound n)

end SarnakK
