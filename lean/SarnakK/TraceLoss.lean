module

public import SarnakK.TraceWeight
public import SarnakK.TraceMean
public import SarnakK.WordProjection

/-!
# A single error at the origin suffices for the entire code

A decoded word agrees with the observation along the enlarged
box. All other information is contained in the one-site loss.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory PrimeTransfer
open scoped Classical NumberField BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K

def traceLoss (e : Coordinates K) (T : Finset (𝓞 K)) (ν : Measure Y)
    (F : Y → ℝ) (y : Y) : ℝ :=
  let a := F y + clipped ν 0 y
  traceWeight e T y * (a^2 + |a|)

theorem traceLoss_nonneg (e : Coordinates K) (T : Finset (𝓞 K)) (ν : Measure Y)
    (F : Y → ℝ) (y : Y) : 0 ≤ traceLoss e T ν F y :=
  mul_nonneg (traceWeight_nonneg _ _ _) (add_nonneg (sq_nonneg _) (abs_nonneg _))

def traceTest (e : Coordinates K) (T : Finset (𝓞 K)) (P : ℕ) (φ : 𝓞 K → ℂ) (y : Y) : ℝ :=
  ‖𝔼 x ∈ cube e P, (traceWeight e T (timedShift e x y) : ℂ) *
    ((timedSign (x : K) y : ℂ) * φ x)‖

variable {e : Coordinates K} {k : ℕ} (B : RowFrame e k) (n : ℕ)
    {Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)} {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]
    {ν : Measure (TimedOrbit K)} [IsFiniteMeasure ν]

theorem TimedSamples.traceTest_eq (h : TimedSamples e Ψ R l ν) :
    ∀ᵐ y ∂ν, ∀ φ, signTest B n φ y = traceTest e (B.T n) (B.P n) φ y := by
  filter_upwards [h.traceWeight_eq B n] with y hy φ
  simp only [signTest,traceTest,hy]

theorem TimedSamples.wordLoss_eq (h : TimedSamples e Ψ R l ν)
    (hΨ : Bornology.IsBounded Ψ) (hb : volume (frontier Ψ) = 0) (hR : Tendsto R l atTop)
    (M : ℝ) (F : Y → ℝ) (pick : Y → B.J n)
    (hc : ∀ᵐ y ∂ν, ∀ i ∈ centredBox e (M * B.P n),
      B.f n (pick y) i = F (timedShift e i y)) :
    wordLoss B n ν (centredBox e (M * B.P n)) pick =ᵐ[ν]
      slideCost e (B.P n) M (traceLoss e (B.T n) ν F) := by
  have ht := (eventually_all_finset (centredBox e (M * B.P n))).mpr
    (fun i _ => h.clipped_shift hΨ hb hR i)
  filter_upwards [ht,h.traceWeight_eq B n,hc] with y hy hw hcode
  unfold wordLoss enlargedCost slideCost
  refine congrArg (fun a : ℝ => a / (cube e (B.P n)).card) (Finset.sum_congr rfl ?_)
  intro i hi
  simp only [traceLoss,hw,hy i hi,hcode i hi]

end SarnakK.OrdinaryLaw
