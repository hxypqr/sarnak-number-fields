module

public import SarnakK.SeedRows

/-!
# Integrability of the loss after a data-dependent choice

A measurable record and the bits on the finite ambient set form a
finite table. Entries away from the active rows need no regularity.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Sampling
open MeasureTheory Filter
open scoped Classical

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem integrable_finite_choice {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {u : X → A} (hu : Measurable u)
    (g : A → X → ℝ) (hg : ∀ a, Integrable (g a) μ) :
    Integrable (fun x => g (u x) x) μ := by
  let h (a : A) := Set.indicator {x : X | u x = a} (g a)
  have hi (a : A) : Integrable (h a) μ :=
    (hg a).indicator (hu (measurableSet_singleton a))
  refine (integrable_finsetSum Finset.univ fun a _ => hi a).congr ?_
  filter_upwards with x
  simp [h,Set.indicator]

theorem integrable_residual {F : X → ℝ} (hi : Integrable F μ)
    (hs : Integrable (fun x => F x ^ 2) μ) (c : ℝ) :
    Integrable (fun x => (F x - c)^2) μ := by
  refine ((hs.sub (hi.mul_const (2*c))).add (integrable_const (c^2))).congr ?_
  filter_upwards with x
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

variable {K T : Type} [DecidableEq K] [Field K] {J V : Finset K}
    [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]

theorem loss_integrable (r : T → Record J V) {t : X → T} (ht : Measurable t)
    {f : X → K → Bool} (hf : ∀ i ∈ V, Measurable (fun x => f x i))
    (F : X → K → ℝ) (hF : ∀ i, Integrable (fun x => F x i) μ)
    (hs : ∀ i, Integrable (fun x => F x i ^ 2) μ) :
    Integrable (fun x => (r (t x)).loss (f x) (F x)) μ := by
  let expand (p : ↥V → Bool) (i : K) := if hi : i ∈ V then p ⟨i,hi⟩ else false
  let u (x : X) : T × (↥V → Bool) := (t x, fun i => f x i.val)
  have hu : Measurable u := ht.prodMk (measurable_pi_iff.mpr fun i => hf i.val i.property)
  let g (z : T × (↥V → Bool)) (x : X) := (r z.1).loss (expand z.2) (F x)
  have hg (z : T × (↥V → Bool)) : Integrable (g z) μ := by
    unfold g Record.loss
    exact integrable_finsetSum _ fun i _ =>
      (integrable_residual (hF i) (hs i) _).const_mul _
  refine (integrable_finite_choice hu g hg).congr ?_
  filter_upwards with x
  exact (r (t x)).loss_congr (f := expand (u x).2) (g := f x)
    (fun i hi => by simp [expand,u,hi]) _

end SarnakK.Sampling
