module

public import SarnakK.RowSignMixedRate

/-!
# A Gowers-power error for prime replacement with variable cutoff
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]

/-- Uniform in both the scale and the cutoff. The CRT cost is
explicit and has at most exponential growth in a polynomial in w. -/
theorem QuantitativeKai.power_rate {e : Coordinates K} (h : QuantitativeKai e)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ I W : ℕ, ∀ i w : ℕ, I ≤ i → W ≤ w →
      classModulus w ≤ i → ∀ R : ℝ, 2^i ≤ R →
      boxUniformity (centredBox e R) m (fun x => principalMangoldt x - primeModel K w x)
        ^ (2^m:ℕ) ≤ (A * classCost K m w) / i + B / w := by
  let S : Finset (Finset (Fin m)) := Finset.univ
  let r := (dedekindZeta_residue K)⁻¹ ^ (2 ^ m : ℕ)
  let L (w : ℕ) := r * ∏ p ∈ Finset.range (w+1), primeFactor K S p
  let M := r * ∏' p : ℕ, primeFactor K S p
  have ht : Tendsto L atTop (𝓝 M) :=
    ((multipliable_primeFactor K S).tendsto_prod_tprod_nat.comp
      (tendsto_add_atTop_nat 1)).const_mul r
  obtain ⟨C,hC,hc⟩ := h.classes m hm
  obtain ⟨D,hD,hd⟩ := eulerTail_rate K m
  obtain ⟨I,hI⟩ := eventually_atTop.mp hc
  obtain ⟨W,hW⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (2:ℕ)).and (hd.and ((tendsto_order.mp ht.abs).2
      (|M|+1) (by linarith))))
  let p := ((2^(2^m:ℕ) : ℕ):ℝ)
  have hp : 0 < p := by unfold p; positivity
  refine ⟨p*C,p*(2*(|M|+1)*D),by positivity,by positivity,I,W,?_⟩
  intro i w hi hw hq R hR
  obtain ⟨hw₂,hD',hL⟩ := hW w hw
  obtain ⟨hvol,hclass⟩ := hI i hi R hR w hw₂ hq
  let v := volumeRatio e m R
  have hsmall (T : Finset (Finset (Fin m))) :
      |mixedCubeMoment (centredBox e R) m principalMangoldt (primeModel K w) T - v * L w| ≤
      ((i:ℝ)⁻¹ * C) * classCost K m w + 2 * ((|M|+1)*(D / w)) := by
    refine (abs_sub_le _ (v * primeModelMain K m w T) _).trans
      (add_le_add (quantitative_mixed _ _ _ (by positivity) (hclass T)) ?_)
    rw [← mul_sub,abs_mul]
    refine mul_le_mul hvol ?_ (abs_nonneg _) (by norm_num)
    have he : primeModelMain K m w T - L w = L w * (eulerTail K T w - 1) := by
      change L w * eulerTail K T w - L w = _
      ring
    rw [he,abs_mul]
    exact mul_le_mul hL.le (hD' T) (abs_nonneg _) (by positivity)
  exact (boxUniformity_sub_pow_le _ (by omega : 0 < m) _ _ hsmall).trans_eq
    (by unfold p; ring)

end SarnakK.PrimeClasses
