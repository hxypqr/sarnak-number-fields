module

public import SarnakK.PrefixBridgeWindow
public import SarnakK.CommonSource

/-!
# Mean-square recovery for the common observation

A prefix may use its own larger window. The source, top primes,
and normalizing weights are fixed before integrating that family.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]

variable {ι : Type} [Fintype ι] (D : PrefixBundle e ι)

def PrefixBundle.windowCost (ν : ι → FiniteMeasure Y) (p : 𝓞 K) : ℝ :=
  ∑ i, ∫ y, D.windowError p (ν i) i y ∂(ν i : Measure Y)

theorem PrefixBundle.mean_le (T : Finset (𝓞 K)) [Nonempty ↥T]
    (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hb : volume (frontier Ω) = 0) (hR : Tendsto R (U : Filter ℕ) atTop)
    (Ψ : ι → Set V) (ν : ι → FiniteMeasure Y)
    (hν : ∀ i, TimedSamples e (Ψ i) R (U : Filter ℕ) (ν i : Measure Y))
    (hΨ : ∀ i, Bornology.IsBounded (Ψ i))
    (hs : ∀ i, Ω ⊆ (timeMul e (D.d i)) ⁻¹' (Ψ i))
    (hd : ∀ i, ∀ᵐ y ∂μ, D.w i (timedDilate e (D.d i) y) = D.w i y)
    (hp : ∀ p ∈ T, ∀ᵐ y ∂μ, ∀ i, D.w i (timedDilate e p y) = D.w i y) :
    (𝔼 p : ↥T, sourceSquare e p.val μ D.observe) ≤
      2 * ((𝔼 p : ↥T, D.windowCost ν p.val) + ∫ y, D.defect y ∂μ) := by
  calc
    _ ≤ 𝔼 p : ↥T, 2 * (D.windowCost ν p.val + ∫ y, D.defect y ∂μ) := by
      refine Finset.expect_le_expect fun p _ => ?_
      refine (D.source_le μ p.val (hp p.val p.property)).trans
        (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by norm_num))
      exact Finset.sum_le_sum fun i _ =>
        D.pull_window p.val i h hb hR (hν i) (hΨ i) (hs i) (hd i)
    _ = _ := by rw [← Finset.mul_expect,Finset.expect_add_distrib,Fintype.expect_const]

set_option maxHeartbeats 1200000 in
theorem prefix_source_limit {I : ℕ → Type} [∀ n, Fintype (I n)]
    (D : ∀ n, PrefixBundle e (I n)) (T : ℕ → Finset (𝓞 K))
    (hne : ∀ n, Nonempty ↥(T n))
    (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hb : volume (frontier Ω) = 0) (hR : Tendsto R (U : Filter ℕ) atTop)
    (Ψ : ∀ n, I n → Set V) (ν : ∀ n, I n → FiniteMeasure Y)
    (hν : ∀ n i, TimedSamples e (Ψ n i) R (U : Filter ℕ) (ν n i : Measure Y))
    (hΨ : ∀ n i, Bornology.IsBounded (Ψ n i))
    (hs : ∀ n i, Ω ⊆ (timeMul e ((D n).d i)) ⁻¹' (Ψ n i))
    (hd : ∀ n i, ∀ᵐ y ∂μ, (D n).w i (timedDilate e ((D n).d i) y) = (D n).w i y)
    (hp : ∀ n, ∀ p ∈ T n, ∀ᵐ y ∂μ, ∀ i, (D n).w i (timedDilate e p y) = (D n).w i y)
    (hw : Tendsto (fun n => 𝔼 p : ↥(T n), (D n).windowCost (ν n) p.val) atTop (𝓝 0))
    (hm : Tendsto (fun n => ∫ y, (D n).defect y ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => 𝔼 p : ↥(T n), sourceSquare e p.val μ (D n).observe) atTop (𝓝 0) := by
  have ht := (hw.add hm).const_mul 2
  rw [add_zero,mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => Finset.expect_nonneg (fun _ _ => sourceSquare_nonneg _ _ _ _)) ?_
  intro n
  let _ := hne n
  exact (D n).mean_le (T n) h hb hR (Ψ n) (ν n) (hν n) (hΨ n) (hs n) (hd n) (hp n)

end SarnakK.OrdinaryLaw
