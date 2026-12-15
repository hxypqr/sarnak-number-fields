module

public import SarnakK.SwapSlice
public import SarnakK.ExteriorLimit

/-!
# Visibility of the exchanged predictor

For each requested precision the fitted cylinder may change its support.
Choose the prime denominators after that support is known. Every sign
read by the resulting predictor is then outside the forbidden set E.
This gives approximations in the exterior sigma field even when the
original cylinder itself uses signs in E.
-/

@[expose] public section
noncomputable section
namespace SarnakK.ExteriorSwap.Slices
open MeasureTheory Filter OrdinaryLaw
open scoped NumberField BigOperators Topology

variable {K : Type} [Field K] [NumberField K]
variable {X B : Type} {m : MeasurableSpace X} [mX : MeasurableSpace X] [MeasurableSpace B]

/-- A cylinder makes only the queries in J. -/
def cylinder {J : Finset K} (f : B × (↥J → ℝ) → ℝ) (t : B) (u : K → ℝ) : ℝ :=
  f (t, fun j => u j.val)

private theorem measurable_tuple {Y : Type} (mY : MeasurableSpace Y) {J : Type}
    (g : Y → J → ℝ) (hg : ∀ j, Measurable[mY] fun y => g y j) : Measurable[mY] g := by
  let _ : MeasurableSpace Y := mY
  exact measurable_pi_iff.mpr hg

theorem measurable_predictor {I : Type} [Fintype I] (S : Slices K X B I)
    {J : Finset K} (E : Finset K)
    (f : B × (↥J → ℝ) → ℝ) (hf : Measurable f) (hJ : 0 ∉ J)
    (haux : Measurable[m] S.aux) (hmove : ∀ i, Measurable (S.move i))
    (hM : ∀ i, Measurable (S.M (S.p i)))
    (hs : ∀ j ∉ E, Measurable[m] (fun x => S.signs x j))
    (hbig : ∀ i, swapCutoff J E < Ideal.absNorm (Ideal.span {S.q i})) :
    Measurable[m] (predictor S.P (S.word (cylinder f))) := by
  have hw (i : I) : Measurable[m] (S.word (cylinder f) i) := by
    have hread : Measurable[m] (fun x => fun j : ↥J =>
        S.signs x ((S.p i : K) / S.q i * j.val)) := by
      refine measurable_tuple m _ ?_
      intro j
      exact hs _ (swap_avoids J E (S.primeQ i) (S.primeP i) (S.distinct i)
        (hbig i) j.property (fun he => hJ (he ▸ j.property)))
    exact hf.comp (((hmove i).comp haux).prodMk hread)
  have hclip : Continuous clip := by unfold clip; fun_prop
  have hsum : Measurable[m] (fun x => ∑ i, S.P i x * S.word (cylinder f) i x) := by
    apply Finset.measurable_sum
    intro i _
    exact ((hM i).comp haux).mul (hw i)
  exact hclip.measurable.comp hsum

/-- The observation space and source law are fixed. Each n may have a
different larger window, set of prime pairs, and set of queries.
The limiting inputs are vanishing left variance and an increasingly
accurate original fit on the larger window. -/
theorem approx_of_sequence {I : ℕ → Type} [∀ n, Fintype (I n)]
    (S : ∀ n, Slices K X B (I n))
    {μ : Measure X} [IsFiniteMeasure μ] {F : X → ℝ}
    (hμ : ∀ n, (S n).μ = μ) (hF : ∀ n, (S n).F = F)
    (hFm : Measurable F) (hF₁ : ∀ᵐ x ∂μ, |F x| ≤ 1)
    (hm : m ≤ mX) (E : Finset K)
    (J : ℕ → Finset K) (f : ∀ n, B × (↥(J n) → ℝ) → ℝ)
    (hf : ∀ n, Measurable (f n)) (hJ : ∀ n, 0 ∉ J n)
    (haux : ∀ n, Measurable[m] (S n).aux)
    (hmove : ∀ n i, Measurable ((S n).move i))
    (hM : ∀ n i, Measurable ((S n).M ((S n).p i)))
    (hs : ∀ n, ∀ j ∉ E, Measurable[m] (fun x => (S n).signs x j))
    (hbig : ∀ n i, swapCutoff (J n) E < Ideal.absNorm (Ideal.span {(S n).q i}))
    {δ η : ℕ → ℝ} {V L A : ℝ}
    (hδ : ∀ n, 0 < δ n) (hη : ∀ n, 0 < η n)
    (hd : Tendsto δ atTop (𝓝 0)) (he : Tendsto η atTop (𝓝 0))
    (hV : 0 < V) (hL : 0 < L) (hA : 0 ≤ A)
    (hratio : ∀ n i, nrm ((S n).q i) ≤ A * nrm ((S n).p i))
    (ip : ∀ n, Integrable (fun x => (∑ i, (S n).P i x) - 1) μ)
    (ip₂ : ∀ n, Integrable (fun x => ((∑ i, (S n).P i x) - 1) ^ 2) μ)
    (iq₂ : ∀ n, Integrable (fun y => (∑ i, (S n).Q i y) ^ 2) (S n).ν)
    (ie₂ : ∀ n, Integrable (fun y => (S n).err (cylinder (f n)) y ^ 2) (S n).ν)
    (ib : ∀ n i, Integrable (fun x =>
      (S n).P i x * |F x - (S n).word (cylinder (f n)) i x|) μ)
    (iqe : ∀ n i, Integrable (fun y =>
      (S n).Q i y * (S n).err (cylinder (f n)) y) (S n).ν)
    (hmass : μ.real Set.univ ≤ V ^ 2)
    (hvar : ∀ n, (∫ x, ((∑ i, (S n).P i x) - 1) ^ 2 ∂μ) ≤ δ n ^ 2)
    (hsecond : ∀ n, (∫ y, (∑ i, (S n).Q i y) ^ 2 ∂(S n).ν) ≤ L ^ 2)
    (hfit : ∀ n, (∫ y, (S n).err (cylinder (f n)) y ^ 2 ∂(S n).ν) ≤ η n ^ 2) :
    @ExteriorProducts.Approx X mX μ m F := by
  let _ : MeasurableSpace X := mX
  have ht : Tendsto (fun n => 2 * (δ n * V + A * (L * η n))) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, zero_add] using
      ((hd.mul_const V).add ((he.const_mul L).const_mul A)).const_mul 2
  intro ε hε
  obtain ⟨n, hn⟩ := ((tendsto_order.mp ht).2 ε hε).exists
  let g := predictor (S n).P ((S n).word (cylinder (f n)))
  have hg : Measurable[m] g := (S n).measurable_predictor E (f n) (hf n) (hJ n)
    (haux n) (hmove n) (hM n) (hs n) (hbig n)
  have hg' : Measurable g := hg.mono hm le_rfl
  have ig : Integrable (fun x => (F x - g x) ^ 2) μ := by
    have hmeas : Measurable (fun x => (F x - g x) ^ 2) := by fun_prop
    refine (integrable_const (μ := μ) (2 ^ 2 : ℝ)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hF₁] with x hx
    have hbound : |F x - g x| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add hx
        (predictor_bound (S n).P ((S n).word (cylinder (f n))) x)).trans (by norm_num))
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hbound 2
  refine ⟨g, hg.stronglyMeasurable.aestronglyMeasurable, ig, ?_⟩
  let _ : IsFiniteMeasure (S n).μ := by rw [hμ n]; infer_instance
  have h := (S n).error (cylinder (f n)) (hδ n) hV hL (hη n) hA (hratio n)
    (by rw [hμ n, hF n]; exact hF₁)
    (by rw [hμ n, hF n]; exact ig)
    (by rw [hμ n]; exact ip n) (by rw [hμ n]; exact ip₂ n)
    (iq₂ n) (ie₂ n) (by rw [hμ n, hF n]; exact ib n) (iqe n)
    (by rw [hμ n]; exact hmass) (by rw [hμ n]; exact hvar n) (hsecond n) (hfit n)
  rw [hμ n, hF n] at h
  exact h.trans hn.le

end SarnakK.ExteriorSwap.Slices
