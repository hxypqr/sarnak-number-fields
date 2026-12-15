module

public import SarnakK.FractionalSign
public import SarnakK.SingleRecovery

/-!
# The remaining ordinary-law test, based at the origin

The cutoff is a compact archimedean slice with the exact compensating
norm weight. The arithmetic test uses only a character of a finite
quotient and a cylinder of the K-indexed process containing coordinate
zero. Translation to zero is made in the ordinary window, *after* the
annulus has been removed. Thus no regularity of a moving sliced
boundary has to be assumed.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology MeasureTheory
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]

theorem RegularWindows.shift_complex_zero {G : Type} [AddCommGroup G]
    {S : ℝ → Finset G} {D : ℝ → ℝ} (reg : RegularWindows S D)
    (f : G → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (a : G)
    (h : Tendsto (fun R => (∑ n ∈ S R, f n) / (D R : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun R => (∑ n ∈ S R, f (n+a)) / (D R : ℂ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  filter_upwards [reg.pos, reg.shift a _ hδ, Metric.tendsto_nhds.mp h (ε/2) (half_pos hε)]
    with R hR hs hm
  let x := ∑ n ∈ S R, f (n+a)
  let y := ∑ n ∈ S R, f n
  let re : ℂ →+ ℝ := { toFun := Complex.re, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let im : ℂ →+ ℝ := { toFun := Complex.im, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hre : |(x-y).re| ≤ ε / 4 * D R := by
    change |re (x-y)| ≤ _
    unfold x y
    rw [map_sub, map_sum, map_sum]
    exact hs (fun n => (f n).re) (fun n => (Complex.abs_re_le_norm _).trans (hf n))
  have him : |(x-y).im| ≤ ε / 4 * D R := by
    change |im (x-y)| ≤ _
    unfold x y
    rw [map_sub, map_sum, map_sum]
    exact hs (fun n => (f n).im) (fun n => (Complex.abs_im_le_norm _).trans (hf n))
  have hd : ‖(x-y) / (D R : ℂ)‖ ≤ ε / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_le_iff₀ hR]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith only [hre,him])
  rw [dist_zero_right] at hm ⊢
  change ‖x / (D R : ℂ)‖ < ε
  rw [← sub_add_cancel x y, add_div]
  exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hd hm).trans_eq (add_halves ε))

def CylinderRecovery (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (e : Coordinates K) (r : ℕ), 2 ≤ r →
    (∀ L : ℝ, 1 < L →
      Tendsto (fun h => limsup (localAverage e r L h) atTop) atTop (𝓝 0)) →
    ∀ Ω : Set (Fin (Module.finrank ℚ K) → ℝ), Bornology.IsBounded Ω →
      volume (frontier Ω) = 0 →
    ∀ {α : Type} (s : Finset α), 2 ≤ s.card → s.card ≤ r + 1 →
    ∀ d : α → 𝓞 K, Set.InjOn d ↑s → (∃ j ∈ s, d j = 0) →
    ∀ χ : 𝓞 K → ℂ, PeriodicWeight χ →
      (∀ x y, χ (x+y) = χ x * χ y) → (∀ n, ‖χ n‖ = 1) →
    ∀ᶠ L : ℝ in atTop, Tendsto (fun R => harmonicSlice e Ω L R
      (fun n => χ n * ((∏ j ∈ s, OrdinaryLaw.orbit n (d j : K) : ℝ) : ℂ))) atTop (𝓝 0)

theorem multi_shift_of_cylinders (h : CylinderRecovery K) : MultiShiftRecovery K := by
  intro e r hr hl Ω hΩ hb α s hs hk d hd c hc
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  let a := d i
  let b (j : α) := d j - a
  have hinj : Set.InjOn b ↑s := by
    intro x hx y hy he
    exact hd hx hy (sub_left_inj.mp he)
  have hz : ∃ j ∈ s, b j = 0 := ⟨i,hi,sub_self _⟩
  let prod (u : α → 𝓞 K) (n : 𝓞 K) : ℂ :=
    ((∏ j ∈ s, weight .liouville (n + u j) : ℝ) : ℂ)
  have hp (u : α → 𝓞 K) (n : 𝓞 K) : ‖prod u n‖ ≤ 1 := by
    unfold prod
    rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_weight_le_one _ _)
  have phase (χ : 𝓞 K → ℂ) (hχ : PeriodicWeight χ)
      (ha : ∀ x y, χ (x+y) = χ x * χ y) (hu : ∀ n, ‖χ n‖ = 1) :
      Tendsto (fun R => (∑ n ∈ region e Ω R, χ n * prod d n) /
        ((R ^ Module.finrank ℚ K : ℝ) : ℂ)) atTop (𝓝 0) := by
    let f (n : 𝓞 K) := χ n * prod b n
    have hf (n : 𝓞 K) : ‖f n‖ ≤ 1 := by
      simp only [f, norm_mul, hu, one_mul]
      exact hp b n
    have heq (n : 𝓞 K) (j : α) :
        OrdinaryLaw.orbit n (b j : K) = weight .liouville (n + b j) :=
      OrdinaryLaw.sign_integral (n + b j)
    have hsli := h e r hr hl Ω hΩ hb s hs hk b hinj hz χ hχ ha hu
    simp only [heq] at hsli
    have ht := ordinary_of_harmonicSlices e Ω hΩ f zero_lt_one hf hsli
    have htr := (regular_region e Ω hΩ hb).shift_complex_zero f hf a ht
    have hmul := htr.const_mul (χ (-a))
    rw [mul_zero] at hmul
    refine hmul.congr' (Eventually.of_forall fun R => ?_)
    dsimp only
    rw [← mul_div_assoc, Finset.mul_sum]
    refine congrArg (fun z : ℂ => z / ((R ^ Module.finrank ℚ K : ℝ) : ℂ))
      (Finset.sum_congr rfl fun n _ => ?_)
    have hx : prod b (n+a) = prod d n := by
      unfold prod
      have he (j : α) : n + a + b j = n + d j := by unfold b; abel
      simp only [he]
    unfold f
    rw [hx, ← mul_assoc, ← ha, show -a + (n+a) = n by abel]
  obtain ⟨β,t,w,ψ,hψ,hu,hper,he⟩ := periodic_fourier_finite hc
  have hh := tendsto_finsetSum t (fun j _ =>
    (phase (ψ j) (hper j) (hψ j) (hu j)).const_mul (w j))
  simp only [mul_zero, Finset.sum_const_zero] at hh
  refine hh.congr' (Eventually.of_forall fun R => ?_)
  dsimp only
  simp only [prod, he, Finset.sum_mul, mul_assoc, Finset.sum_div, Finset.mul_sum, ← mul_div_assoc]
  exact Finset.sum_comm

theorem both_of_short_and_cylinders (hs : ShortBoxTarget K) (hc : CylinderRecovery K) :
    Theorem12 K ∧ Theorem11 K :=
  both_of_short_and_multi hs (multi_shift_of_cylinders hc)

end SarnakK
