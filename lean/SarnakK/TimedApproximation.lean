module

public import SarnakK.TimedVariance
public import SarnakK.TimedExchange
public import SarnakK.TimedCylinder
public import SarnakK.BoundedExchange
public import SarnakK.IdealPair
public import SarnakK.SwapSupply
public import SarnakK.TimedMoment

/-!
# An exterior approximation from actual prime pairs

First fit the prediction on the larger region. Only then choose a
family of pairs avoiding the finite set queried by that fit. The
normalizing mass uses the left primes alone. Ordering each pair by
norm bounds the right mass by the left mass.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory ExteriorWindow
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Y" => TimedOrbit K

private theorem exchange_parameters (a b ε : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε) :
    ∃ v L δ N : ℝ, 0 < v ∧ 0 < L ∧ 0 < δ ∧ 1 ≤ N ∧ a ≤ v ^ 2 ∧
      2 * (δ * v + L * δ) ≤ ε ∧ ∀ M : ℝ, N ≤ M →
        a * (1 / M) ≤ δ ^ 2 ∧ b * (1 + 1 / M) ≤ L ^ 2 := by
  let v := a + 1
  let L := b + 1
  let δ := ε / (2 * (v + L))
  have hv : 0 < v := by unfold v; positivity
  have hL : 0 < L := by unfold L; positivity
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨v,L,δ,max 1 (a / δ^2),hv,hL,hd,le_max_left _ _,?_,?_,?_⟩
  · unfold v
    nlinarith [sq_nonneg a]
  · apply le_of_eq
    rw [show 2 * (δ * v + L * δ) = δ * (2 * (v + L)) from by ring]
    exact div_mul_cancel₀ ε (by positivity)
  · intro M hM
    have h1 := (le_max_left _ _).trans hM
    have hm := zero_lt_one.trans_le h1
    constructor
    · rw [← mul_div_assoc,mul_one,div_le_iff₀ hm,mul_comm]
      exact (div_le_iff₀ (sq_pos_of_pos hd)).mp ((le_max_right _ _).trans hM)
    · have ht : 1 + 1/M ≤ 2 := by linarith [one_div_le_one_div_of_le zero_lt_one h1]
      refine (mul_le_mul_of_nonneg_left ht hb).trans ?_
      unfold L
      nlinarith [sq_nonneg b]

set_option maxHeartbeats 2400000 in
theorem TimedSamples.finite_approx_by_exchange {e : Coordinates K} {Ω Ψ : Set V}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {μ ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν)
    (hΨ : Bornology.IsBounded Ψ) (hb' : volume (frontier Ψ) = 0)
    {T : ℕ → Finset (𝓞 K)} {A : ℝ}
    (hbal : ∀ n, ∀ p ∈ T n, ∀ q ∈ T n,
      (timeMul e p) ⁻¹' Ω ⊆ (timeMul e q) ⁻¹' Ψ)
    (hsupply : ∀ (J E : Finset K) (N : ℝ), Nonempty (SwapPairs.Exchange T J E A N)) :
    FiniteApprox μ := by
  intro E ε hε
  obtain ⟨v,L,δ,N,hv,hL,hd,hN,hmass,hε',hbound⟩ :=
    exchange_parameters (μ.real Set.univ) (ν.real Set.univ) ε
      measureReal_nonneg measureReal_nonneg hε
  obtain ⟨J,hJ,f,hf,hf',_,hfit⟩ := prediction_cylinder ν (δ ^ 2) (sq_pos_of_pos hd)
  obtain ⟨D⟩ := hsupply J E N
  let _ := D.rows
  let p (i : D.Row) := D.el i false
  let q (i : D.Row) := D.el i true
  let M := swapMass (fun i => Ideal.span {p i})
  have hm : N ≤ M := by
    simpa only [M, swapMass, p, one_div, SwapPairs.norm] using D.mass
  have h1 := hN.trans hm
  have hM := zero_lt_one.trans_le h1
  have hq : swapMass (fun i => Ideal.span {q i}) ≤ M := by
    unfold M swapMass
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [one_div,SwapPairs.norm] using
      one_div_le_one_div_of_le (D.ratio i).1 (D.ratio i).2.1
  have hc (u : Bool) : Pairwise (fun i j => IsCoprime (Ideal.span {D.el i u})
      (Ideal.span {D.el j u})) := by
    intro i j hij
    exact prime_ideal_coprime (Ideal.isPrime_of_prime (D.prime i u)) (D.prime i u).ne_zero
      (Ideal.isPrime_of_prime (D.prime j u)) (D.prime j u).ne_zero
      (fun he => hij (D.distinct i j u u he).1)
  let P (i : D.Row) (x : Y) := markBase e (p i) (timedData K x) / M
  let Q (i : D.Row) (x : Y) := markBase e (q i) (timedData K x) / M
  let b (i : D.Row) := moveWord e (p i) (q i) f
  let err (x : Y) := |prediction ν 0 x - fitWord f x|
  have hbase : Measurable[finiteExterior E] (timedData K) := (timedData_visible K).mono le_sup_left le_rfl
  have hP (i : D.Row) : Measurable[finiteExterior E] (P i) :=
    ((measurable_markBase e (p i)).comp hbase).div_const M
  have hQ (i : D.Row) : Measurable (Q i) :=
    ((measurable_markBase e (q i)).comp (measurable_timedData K)).div_const M
  have hword (i : D.Row) : Measurable[finiteExterior E] (b i) := by
    refine moveWord_avoids e (p i) (q i) hf ?_
    intro j hj he
    exact D.avoids i true hj (fun h0 => hJ (h0 ▸ hj)) he
  have herr : Measurable err := ((prediction_measurable ν 0).sub (fitWord_measurable hf)).abs
  have herr' : ∀ᵐ x ∂ν, |err x| ≤ 2 := by
    filter_upwards [prediction_bound ν 0] with x hx
    unfold err
    rw [abs_abs]
    exact (abs_sub _ _).trans ((add_le_add hx (show |fitWord f x| ≤ 1 from hf' _)).trans
      (by norm_num))
  have hmark (a : 𝓞 K) (x : Y) : 0 ≤ markBase e a (timedData K x) / M ∧
      markBase e a (timedData K x) / M ≤ 1 :=
    ⟨div_nonneg (markBase_nonneg e a _) hM.le,(div_le_one hM).mpr
      ((markBase_le_one e a _).trans h1)⟩
  have hvar : (∫ x, ((∑ i, P i x) - 1) ^ 2 ∂μ) ≤ δ ^ 2 := by
    have hh := h.markBase_variance (h.stationary hΩ hb hR) p
      (fun i => (D.prime i false).ne_zero) (hc false) hM (le_refl M)
    rw [show swapMass (fun i => Ideal.span {p i}) / M = 1 from div_self hM.ne'] at hh
    exact hh.trans (hbound M hm).1
  have hsecond : (∫ x, (∑ i, Q i x) ^ 2 ∂ν) ≤ L ^ 2 :=
    (hν.markBase_second (hν.stationary hΨ hb' hR) q
      (fun i => (D.prime i true).ne_zero) (hc true) hM hq).trans (hbound M hm).2
  have he : (∫ x, err x ^ 2 ∂ν) ≤ δ ^ 2 := by
    simp only [err,sq_abs]
    exact hfit.le
  have hswap (i : D.Row) :
      (∫ x, P i x * |prediction μ 0 x - b i x| ∂μ) ≤ ∫ x, Q i x * err x ∂ν := by
    obtain ⟨n,hn⟩ := D.source i
    exact h.exchange_error hΩ hb hR hν hΨ (D.prime i false) (D.prime i true)
      (hbal n _ (hn false) _ (hn true)) hf hf' hM
  obtain ⟨g,hg,hi,hg'⟩ := ExteriorSwap.approx_of_bounded_exchange (μ := μ) (ν := ν)
    (finiteExterior_le E) (prediction μ 0) P b Q err hd hv hL
    (prediction_measurable μ 0) hP hword hQ herr (prediction_bound μ 0)
    (fun i => hmark (p i)) (fun _ _ => hf' _) (fun i => hmark (q i)) herr' hmass
    hvar hsecond he hswap
  exact ⟨g,hg,hi,hg'.trans hε'⟩

theorem TimedSamples.approx_by_exchange {e : Coordinates K} {Ω Ψ : Set V}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {μ ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν)
    (hΨ : Bornology.IsBounded Ψ) (hb' : volume (frontier Ψ) = 0)
    {T : ℕ → Finset (𝓞 K)} {A : ℝ}
    (hbal : ∀ n, ∀ p ∈ T n, ∀ q ∈ T n,
      (timeMul e p) ⁻¹' Ω ⊆ (timeMul e q) ⁻¹' Ψ)
    (hsupply : ∀ (J E : Finset K) (N : ℝ), Nonempty (SwapPairs.Exchange T J E A N)) :
    TimedApprox μ :=
  (h.finite_approx_by_exchange hΩ hb hR hν hΨ hb' hbal hsupply).single

end SarnakK.OrdinaryLaw
