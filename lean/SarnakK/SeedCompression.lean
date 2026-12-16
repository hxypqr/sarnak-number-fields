module

public import SarnakK.MeasurableDictionary

/-!
# Compression of the first dictionary in the limit law

The finite sampling estimate holds for each record and each choice of
signs. In a probability space the same dictionary works for every sample,
including samples for which the active set or the surviving divisors change.
The comparison target may be an unbounded representative of an L² class.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Sampling
open MeasureTheory Filter
open scoped Classical

variable {K T X : Type} [DecidableEq K] [Field K] {J V : Finset K}

def Record.deviation (r : Record J V) (F v : K → ℝ) : ℝ :=
  ∑ i ∈ r.active, r.ρ i * (F i - v i)^2

theorem Record.deviation_nonneg (r : Record J V) (F v : K → ℝ) :
    0 ≤ r.deviation F v :=
  Finset.sum_nonneg fun i hi => mul_nonneg (r.pos i hi) (sq_nonneg _)

theorem Record.deviation_triangle (r : Record J V) (f : K → Bool) (F v : K → ℝ) :
    r.deviation F v ≤ 2 * r.loss f F + 2 * r.loss f v := by
  unfold deviation loss
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  let b := truncated (r.D i) (fun d => r.a i d f) (r.w i)
  have h : (F i - v i)^2 ≤ 2*(F i - b)^2 + 2*(v i - b)^2 := by
    nlinarith only [sq_nonneg (F i + v i - 2*b)]
  exact (mul_le_mul_of_nonneg_left h (r.pos i hi)).trans_eq (by dsimp [b]; ring)

variable [Fintype T] [Nonempty T] [MeasurableSpace T] [MeasurableSingletonClass T]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

set_option maxHeartbeats 900000 in
theorem initial_dictionary (r : T → Record J V) (hJ : ∀ s ∈ J, s ≠ 0)
    {θ U S E : ℝ} (hθ : 0 < θ) (h1 : θ ≤ 1) (hU : 0 < U) (hs : 0 < S) (he : 0 < E)
    (hw : ∀ t, ∀ i ∈ (r t).active, U ≤ (r t).w i)
    (hsize : ∀ t, (r t).eligible.card * θ ≤ S)
    (hE : ∀ t, (∑ i ∈ (r t).active, (r t).ρ i) * ((J.card : ℝ)^2 / (U * θ^J.card)) ≤ E)
    {m : ℕ} (hm : 2 * S ≤ m) (t : X → T) (f : X → K → Bool)
    (ht : Measurable t) (hf : ∀ i ∈ V, Measurable (fun x => f x i))
    (F : X → K → ℝ) (hi : Integrable (fun x => (r (t x)).loss (f x) (F x)) μ) :
    ∃ D : Finset (K → ℝ), D.Nonempty ∧
      Real.log (2 * (D.card : ℝ)) ≤
        Real.log (2 * (Fintype.card T : ℝ)) + m * Real.log ((V.card : ℝ) * 2 + 1) ∧
      (∀ v ∈ D, ∀ i, |v i| ≤ 1) ∧
      ∃ v : X → K → ℝ, Measurable v ∧ (∀ x, v x ∈ D) ∧
        (∫ x, (r (t x)).deviation (F x) (v x) ∂μ) ≤
          2 * (∫ x, (r (t x)).loss (f x) (F x) ∂μ) + 4 * E := by
  obtain ⟨v,hv,h⟩ := measurable_dictionary r hJ hθ h1 hU hs he hw hsize hE hm t f ht hf
  let z : T × MaskCode V m := (Classical.arbitrary T, fun _ => none)
  have hn : (dictionary r θ m).Nonempty :=
    ⟨_,Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩⟩
  refine ⟨_,hn,dictionary_cost r θ m,dictionary_bound r θ m,v,hv,fun x => (h x).1,?_⟩
  have hi' := hi.const_mul (2 : ℝ)
  refine (integral_mono_of_nonneg (ae_of_all μ fun x =>
    (r (t x)).deviation_nonneg (F x) (v x)) (hi'.add (integrable_const (4 * E))) ?_).trans_eq ?_
  · filter_upwards with x
    exact ((r (t x)).deviation_triangle (f x) (F x) (v x)).trans
      (add_le_add le_rfl (by linarith only [(h x).2]))
  · simp only [Pi.add_apply]
    rw [integral_add hi' (integrable_const _),integral_const_mul,integral_const]
    simp

end SarnakK.Sampling
