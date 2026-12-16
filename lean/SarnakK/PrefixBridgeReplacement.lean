module

public import SarnakK.RowBridgeCRT
public import SarnakK.IdealLaw

/-!
# Replacing the truncated initial weight

The approximation error may depend on every coordinate. Only the
discarded weight and the remaining prefix marks need coprime moduli.
This gives the full cost of the replacement on a timed window without
any uniform bound for the product of the prefix marks.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]
    {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]

/-- The unnormalized mark for a product can be separated after restoring
its ideal norm. This equality holds on each complete residue class. -/
theorem prefix_mark_factor {S : Type} [Fintype S] (q : Ideal (𝓞 K))
    (p : S → Ideal (𝓞 K)) (hq : ∀ i, IsCoprime q (p i))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    {J : Ideal (𝓞 K)} (hJ : J = q * ∏ i, p i) (x : 𝓞 K) :
    (Ideal.absNorm J : ℝ) * (if Ideal.Quotient.mk J x = 0 then (1:ℝ) else 0) =
      (if Ideal.Quotient.mk q x = 0 then (Ideal.absNorm q : ℝ) else 0) *
      ∏ i, (if Ideal.Quotient.mk (p i) x = 0 then (Ideal.absNorm (p i) : ℝ) else 0) := by
  have he : x ∈ J ↔ x ∈ q ∧ ∀ i, x ∈ p i := by
    rw [hJ,← IdealLaw.level_eq_product q p hq hp,Ideal.mem_inf,Ideal.mem_iInf]
  simp only [Ideal.Quotient.eq_zero_iff_mem,he,Finset.prod_ite_zero,
    Finset.mem_univ,true_implies]
  rw [hJ,map_mul,map_prod,Nat.cast_mul,Nat.cast_prod]
  by_cases h : x ∈ q <;> by_cases e : ∀ i, x ∈ p i <;> simp [h,e]

/-- On a sampled orbit the same factorization holds almost everywhere.
The public modulus q can itself be composite. -/
theorem TimedSamples.prefix_mark (h : TimedSamples e Ω R l μ)
    {S : Type} [Fintype S] {q : Ideal (𝓞 K)} (p : S → Ideal (𝓞 K))
    (hq : q ≠ ⊥) (hp : ∀ i, p i ≠ ⊥) (ha : ∀ i, IsCoprime q (p i))
    (hb : Pairwise (fun i j => IsCoprime (p i) (p j)))
    {d : 𝓞 K} (hd : d ≠ 0) (he : Ideal.span {d} = q * ∏ i, p i) :
    ∀ᵐ y ∂μ, (Ideal.absNorm (Ideal.span {d}) : ℝ) * markBase e d (timedData K y) =
      (if readIdeal e q hq y.2 = 0 then (Ideal.absNorm q : ℝ) else 0) *
      ∏ i, (if readIdeal e (p i) (hp i) y.2 = 0 then (Ideal.absNorm (p i) : ℝ) else 0) := by
  have hJ := mt Ideal.span_singleton_eq_bot.mp hd
  have hI := he.trans (IdealLaw.level_eq_product q p ha hb).symm
  have h₁ := h.readIdeal_factor hJ hq (hI.le.trans inf_le_left)
  have h₂ (i : S) := h.readIdeal_factor hJ (hp i)
    (hI.le.trans (inf_le_right.trans (iInf_le p i)))
  filter_upwards [h₁,ae_all_iff.mpr h₂] with y hy hz
  rw [markBase_timedData e d hd,dividesState]
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (readIdeal e (Ideal.span {d}) hJ y.2)
  rw [← hx,Ideal.Quotient.factor_mk] at hy
  have ha' (i : S) := hz i
  simp only [← hx,Ideal.Quotient.factor_mk] at ha'
  simp only [← hx,← hy,← ha']
  exact prefix_mark_factor q p ha hb he x

omit [IsFiniteMeasure μ] in
theorem prefix_residue_integrable (e : Coordinates K)
    {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) [Fintype (𝓞 K ⧸ q)]
    (g : (𝓞 K ⧸ q) → ℝ) {E : Y → ℝ} (hE : Integrable E μ) :
    Integrable (fun y => g (readIdeal e q hq y.2) * E y) μ := by
  let _ := timed_borel K
  have hm := (continuous_readIdeal e q hq g).comp (continuous_snd : Continuous (fun y : Y => y.2))
  refine (hE.norm.const_mul (∑ z, ‖g z‖)).mono'
    (hm.measurable.aestronglyMeasurable.mul hE.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ _)) (norm_nonneg _)

set_option maxHeartbeats 900000 in
theorem TimedSamples.replace_prefix (h : TimedSamples e Ω R l μ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    {q p : Ideal (𝓞 K)} (hq : q ≠ ⊥) (hp : p ≠ ⊥) (hc : IsCoprime q p)
    [Fintype (𝓞 K ⧸ q)] [Fintype (𝓞 K ⧸ p)]
    (G W : (𝓞 K ⧸ q) → ℝ) (L : (𝓞 K ⧸ p) → ℝ)
    (hw : ∀ z, W z ≤ G z) (hl : ∀ z, 0 ≤ L z)
    (hg : (𝔼 z, G z) = 1) (hm : (𝔼 z, L z) = 1)
    (E : Y → ℝ) (hE : Integrable E μ) (he : ∀ᵐ y ∂μ, E y ≤ 4) :
    (∫ y, G (readIdeal e q hq y.2) * (L (readIdeal e p hp y.2) * E y) ∂μ) ≤
    (∫ y, W (readIdeal e q hq y.2) * (L (readIdeal e p hp y.2) * E y) ∂μ) +
      4 * (μ.real Set.univ * (1 - 𝔼 z, W z)) := by
  have hf := prefix_residue_integrable e hp L hE
  have hi := prefix_residue_integrable e hq G hf
  have hj := prefix_residue_integrable e hq W hf
  let g := fun z => G z - W z
  have hd := h.coprime_product hs hq hp hc g L
  have ht : (𝔼 z, g z) = 1 - 𝔼 z, W z := by
    unfold g
    rw [Finset.expect_sub_distrib,hg]
  rw [ht,hm,mul_one] at hd
  have hk : Integrable (fun y => g (readIdeal e q hq y.2) * L (readIdeal e p hp y.2)) μ := by
    have hl' : Integrable (fun y => L (readIdeal e p hp y.2)) μ := by
      simpa only [mul_one] using prefix_residue_integrable e hp L
        (integrable_const (μ := μ) (1:ℝ))
    exact prefix_residue_integrable e hq g hl'
  rw [← hd,← integral_const_mul,← integral_add hj (hk.const_mul 4)]
  refine integral_mono_ae hi (hj.add (hk.const_mul 4)) ?_
  filter_upwards [he] with y hy
  let x := readIdeal e q hq y.2
  let z := readIdeal e p hp y.2
  change G x * (L z * E y) ≤ W x * (L z * E y) + 4 * ((G x - W x) * L z)
  linarith only [mul_le_mul_of_nonneg_left hy
    (mul_nonneg (sub_nonneg.mpr (hw x)) (hl z))]

end SarnakK.OrdinaryLaw
