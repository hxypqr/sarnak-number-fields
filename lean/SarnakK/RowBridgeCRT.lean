module

public import SarnakK.TraceNormalization
public import SarnakK.WordEstimates

/-!
# Independence of the prime trace and the prefix modulus

The prefix weights may inspect all residues modulo a fixed ideal.
A uniform product law follows directly from the timed samples and
coprimality with the period of the top primes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : BallSupply K}
    {W : ℕ → Set (ℤ → ℂ)} {M : ℝ} {L : UpperBox e Ω R U A}

variable {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ] {l : Filter ℕ} [l.NeBot]

theorem TimedSamples.coprime_product (h : TimedSamples e Ω R l μ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    {q p : Ideal (𝓞 K)} (hq : q ≠ ⊥) (hp : p ≠ ⊥) (hc : IsCoprime q p)
    [Fintype (𝓞 K ⧸ q)] [Fintype (𝓞 K ⧸ p)]
    (g : (𝓞 K ⧸ q) → ℝ) (f : (𝓞 K ⧸ p) → ℝ) :
    (∫ y, g (readIdeal e q hq y.2) * f (readIdeal e p hp y.2) ∂μ) =
      μ.real Set.univ * ((𝔼 z, g z) * 𝔼 z, f z) := by
  let E := (Ideal.quotientInfEquivQuotientProd q p hc).toEquiv
  let _ : Fintype (𝓞 K ⧸ (q ⊓ p)) := Fintype.ofEquiv _ E.symm
  have hh : (q ⊓ p) ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp
    ((Ideal.absNorm_ne_zero_iff _).mpr (inferInstance : Finite (𝓞 K ⧸ (q ⊓ p))))
  rw [h.residue_pair_integral hs hh hq hp inf_le_left inf_le_right (fun a b => g a * f b)]
  congr 1
  calc
    _ = 𝔼 t : (𝓞 K ⧸ q) × (𝓞 K ⧸ p), g t.1 * f t.2 := by
      refine Fintype.expect_equiv E _ _ fun z => ?_
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
      rfl
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simp only [← Finset.mul_expect,← Finset.expect_mul]

set_option maxHeartbeats 1400000 in
theorem TimedSamples.trace_coprime (h : TimedSamples e Ω R l μ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    {k : ℕ} (B : RowFrame e k) (n : ℕ)
    {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) (hc : IsCoprime q (rowIdeal B n))
    [Fintype (𝓞 K ⧸ q)] (g : (𝓞 K ⧸ q) → ℝ) (i : 𝓞 K) :
    (∫ y, traceWeight e (B.T n) (timedShift e i y) *
      g (readIdeal e q hq y.2 + Ideal.Quotient.mk q i) ∂μ) =
      μ.real Set.univ * 𝔼 z, g z := by
  let _ := B.inh n
  let _ := B.qall n
  let a := Ideal.Quotient.mk q i
  have hg : (𝔼 z, g (z + a)) = 𝔼 z, g z :=
    Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
  have he := h.coprime_product hs hq (rowIdeal_ne B n) hc
    (fun z => g (z+a)) (fun z => wordMark (principalRow (B.T n)) z i)
  rw [hg,wordMark_mean,mul_one] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [h.traceWeight_eq B n] with y hy
  rw [hy i,mul_comm]
  rfl

def prefixCost (e : Coordinates K) (T : Finset (𝓞 K)) (P : ℕ)
    {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) (g : (𝓞 K ⧸ q) → ℝ) (y : Y) : ℝ :=
  𝔼 i ∈ cube e P, traceWeight e T (timedShift e i y) *
    g (readIdeal e q hq y.2 + Ideal.Quotient.mk q i)

theorem sample_prefixCost (L : UpperBox e Ω R U A) (D : BallCodes A)
    (hR : Tendsto R (U : Filter ℕ) atTop) (n : ℕ)
    {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) (hc : IsCoprime q (rowIdeal (D.frame e 0) n))
    [Fintype (𝓞 K ⧸ q)] (g : (𝓞 K ⧸ q) → ℝ) :
    Integrable (prefixCost e (A.T (D.P n)) (D.P n) hq g) (sampleLaw L D n) ∧
    (∫ y, prefixCost e (A.T (D.P n)) (D.P n) hq g y ∂sampleLaw L D n) =
      𝔼 z, g z := by
  let _ := timed_borel K
  let ν : Measure Y := L.law (D.P n)
  let m := sampleLaw L D n
  let T := A.T (D.P n)
  let u (i : 𝓞 K) (y : Y) := traceWeight e T (timedShift e i y) *
    g (readIdeal e q hq y.2 + Ideal.Quotient.mk q i)
  have ht := sample_traceWeight L D hR n
  have hw := integrable_of_integral_eq_one ht
  have hi (i) : Integrable (u i) m := by
    have hg := (continuous_readIdeal e q hq (fun z => g (z + Ideal.Quotient.mk q i))).comp
      (continuous_snd : Continuous (fun y : Y => y.2))
    have hm : Measurable (u i) :=
      ((traceWeight_measurable e T).comp (continuous_timedShift e i).measurable).mul hg.measurable
    have hshift := (sample_stationary L D hR n i).integrable_comp_of_integrable hw
    refine (hshift.mul_const (∑ z, |g z|)).mono' hm.aestronglyMeasurable ?_
    filter_upwards with y
    simp only [u,Real.norm_eq_abs,abs_mul,abs_of_nonneg (traceWeight_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun z _ => abs_nonneg (g z)) (Finset.mem_univ _))
      (traceWeight_nonneg _ _ _)
  have hu (i) : (∫ y, u i y ∂m) = 𝔼 z, g z := by
    have he := (L.samples (D.P n)).trace_coprime (L.stationary hR _) (D.frame e 0) n hq hc g i
    change (∫ y, u i y ∂ν) = ν.real Set.univ * 𝔼 z, g z at he
    rw [show m = unitMass ν from rfl,unitMass_integral,he,
      ← mul_assoc,inv_mul_cancel₀ (sample_mass_positive L D hR n).ne',one_mul]
  have hn : 0 < (cube e (D.P n)).card := by
    rw [card_cube]
    exact pow_pos (codes_positive D n) _
  change Integrable (fun y => 𝔼 i ∈ cube e (D.P n), u i y) m ∧
    (∫ y, 𝔼 i ∈ cube e (D.P n), u i y ∂m) = _
  simp only [Finset.expect_eq_sum_div_card]
  refine ⟨(integrable_finsetSum _ (f := u) (fun i _ => hi i)).div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ (f := u) (fun i _ => hi i)]
  simp only [hu,Finset.sum_const,nsmul_eq_mul]
  simpa only [Finset.expect_eq_sum_div_card] using
    mul_div_cancel_left₀ (𝔼 z, g z) (by positivity : ((cube e (D.P n)).card : ℝ) ≠ 0)

end SarnakK.OrdinaryLaw
