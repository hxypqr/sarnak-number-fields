module

public import SarnakK.ExchangeMoments
public import SarnakK.SwapVisible

/-!
# From the two residue marginals to exterior approximation

Fix a cylinder of squared error at most η² on the larger window. Request
reciprocal mass at least max(1, V²/η²) after fixing its support, where V²
bounds the mass of the smaller window. The left variance is then at most
η², and the right second moment costs at most twice the mass on the
larger window. The two residue projections may have different moduli.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open MeasureTheory Filter
open scoped NumberField Classical BigOperators Topology

attribute [local instance] SarnakK.SwapPairs.Exchange.rows

variable {K : Type} [Field K] [NumberField K]
    {T : ℕ → Finset (𝓞 K)} {E : Finset K} {A : ℝ}

namespace SwapPairs.Exchange

variable {X : Type} [MeasurableSpace X] {J : Finset K} {R : ℝ}
    {D : Exchange T J E A R} {u : Bool} {μ : Measure X}

/-- A uniform finite projection of the time window, with the marks
read from that projection. No independence from the signs is assumed. -/
structure Marginal (D : Exchange T J E A R) (u : Bool) (μ : Measure X)
    (p : D.Row → X → ℝ) where
  L : Ideal (𝓞 K)
  [finiteQ : Fintype (𝓞 K ⧸ L)]
  factors : ∀ i, L ≤ D.side u i
  Z : X → 𝓞 K ⧸ L
  fibres : ∀ z, MeasurableSet {x | Z x = z}
  law : ∀ f : 𝓞 K ⧸ L → ℝ, (∫ x, f (Z x) ∂μ) = μ.real Set.univ * 𝔼 z, f z
  mark : p = fun i x => D.normalized u factors i (Z x)

variable {p : D.Row → X → ℝ}

theorem Marginal.integrable [IsFiniteMeasure μ] (W : Marginal D u μ p) (g : ℝ → ℝ) :
    Integrable (fun x => g (∑ i, p i x)) μ := by
  let _ := W.finiteQ
  let f := fun z : 𝓞 K ⧸ W.L => g (∑ i, D.normalized u W.factors i z)
  have he : (fun x => g (∑ i, p i x)) =
      fun x => ∑ z, ({y | W.Z y = z} : Set X).indicator (fun _ => f z) x := by
    funext x
    rw [Finset.sum_eq_single (W.Z x)]
    · rw [Set.indicator_of_mem (show x ∈ {y | W.Z y = W.Z x} from rfl)]
      simp only [W.mark, f]
    · exact fun z _ hne => Set.indicator_of_notMem
        (show x ∉ {y | W.Z y = z} from Ne.symm hne) _
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [he]
  exact integrable_finsetSum _ fun z _ => (integrable_const (f z)).indicator (W.fibres z)

theorem Marginal.variance (W : Marginal D false μ p)
    {V η : ℝ} (hη : 0 < η) (hV : μ.real Set.univ ≤ V ^ 2)
    (hR : max 1 (V ^ 2 / η ^ 2) ≤ R) :
    (∫ x, ((∑ i, p i x) - 1) ^ 2 ∂μ) ≤ η ^ 2 := by
  let _ := W.finiteQ
  have hm := hR.trans D.mass_le_left
  have hpos : 0 < D.leftMass := zero_lt_one.trans_le ((le_max_left _ _).trans hm)
  have hv := D.left_variance hpos W.factors W.Z measureReal_nonneg W.law
  simp only [W.mark]
  refine hv.trans ((div_le_iff₀ hpos).mpr (hV.trans ?_))
  rw [mul_comm]
  exact (div_le_iff₀ (pow_pos hη 2)).mp ((le_max_right _ _).trans hm)

theorem Marginal.second (W : Marginal D true μ p) (hR : 1 ≤ R) :
    (∫ x, (∑ i, p i x) ^ 2 ∂μ) ≤ μ.real Set.univ * 2 := by
  let _ := W.finiteQ
  have hm := hR.trans D.mass_le_left
  have hpos : 0 < D.leftMass := zero_lt_one.trans_le hm
  have hv := D.right_second hpos W.factors W.Z measureReal_nonneg W.law
  simp only [W.mark]
  refine hv.trans (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
  have h : 1 / D.leftMass ≤ 1 := (div_le_iff₀ hpos).mpr (by simpa only [one_mul] using hm)
  linarith only [h]

end SwapPairs.Exchange

namespace ExteriorSwap.Slices
open SwapPairs

variable {X B : Type} {m : MeasurableSpace X} [mX : MeasurableSpace X] [MeasurableSpace B]

/-- Use the supplied prime pairs on the two windows. Only the fit on
the larger window must tend to zero. The exchange bounds, avoidance,
and all integrability conditions for the pure mark sums follow here. -/
theorem approx_of_exchange {η : ℕ → ℝ} {V L : ℝ}
    (hη : ∀ n, 0 < η n) (he : Tendsto η atTop (𝓝 0))
    (hV : 0 < V) (hL : 0 < L) (hA : 0 ≤ A)
    (J : ℕ → Finset K) (f : ∀ n, B × (↥(J n) → ℝ) → ℝ)
    (D : ∀ n, Exchange T (J n) E A (max 1 (V ^ 2 / η n ^ 2)))
    (S : ∀ n, Slices K X B (D n).Row)
    {μ : Measure X} [IsFiniteMeasure μ] [∀ n, IsFiniteMeasure (S n).ν] {F : X → ℝ}
    (hμ : ∀ n, (S n).μ = μ) (hF : ∀ n, (S n).F = F)
    (hp : ∀ n i, (S n).p i = (D n).el i false)
    (hq : ∀ n i, (S n).q i = (D n).el i true)
    (left : ∀ n, Exchange.Marginal (D n) false μ (S n).P)
    (right : ∀ n, Exchange.Marginal (D n) true (S n).ν (S n).Q)
    (hFm : Measurable F) (hF₁ : ∀ᵐ x ∂μ, |F x| ≤ 1)
    (hm : m ≤ mX) (hf : ∀ n, Measurable (f n)) (hJ : ∀ n, 0 ∉ J n)
    (haux : ∀ n, Measurable[m] (S n).aux)
    (hmove : ∀ n i, Measurable ((S n).move i))
    (hM : ∀ n i, Measurable ((S n).M ((S n).p i)))
    (hs : ∀ n, ∀ j ∉ E, Measurable[m] (fun x => (S n).signs x j))
    (ie₂ : ∀ n, Integrable (fun y => (S n).err (cylinder (f n)) y ^ 2) (S n).ν)
    (ib : ∀ n i, Integrable (fun x =>
      (S n).P i x * |F x - (S n).word (cylinder (f n)) i x|) μ)
    (iqe : ∀ n i, Integrable (fun y =>
      (S n).Q i y * (S n).err (cylinder (f n)) y) (S n).ν)
    (hmass : μ.real Set.univ ≤ V ^ 2)
    (hvol : ∀ n, (S n).ν.real Set.univ * 2 ≤ L ^ 2)
    (hfit : ∀ n, (∫ y, (S n).err (cylinder (f n)) y ^ 2 ∂(S n).ν) ≤ η n ^ 2) :
    @ExteriorProducts.Approx X mX μ m F := by
  let _ : MeasurableSpace X := mX
  refine approx_of_sequence (I := fun n => (D n).Row) S hμ hF hFm hF₁ hm E J f hf hJ
    haux hmove hM hs ?_ hη hη he he hV hL hA ?_
    (fun n => (left n).integrable (fun t => t - 1))
    (fun n => (left n).integrable (fun t => (t - 1) ^ 2))
    (fun n => (right n).integrable (fun t => t ^ 2)) ie₂ ib iqe hmass
    (fun n => (left n).variance (hη n) hmass le_rfl)
    (fun n => ((right n).second (le_max_left _ _)).trans (hvol n)) hfit
  · intro n i
    rw [hq n i]
    exact (le_max_left _ _).trans_lt ((D n).large i true)
  · intro n i
    rw [hq n i, hp n i]
    exact (div_le_iff₀ ((D n).ratio i).1).mp ((D n).ratio i).2.2

end ExteriorSwap.Slices
end SarnakK
