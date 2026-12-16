module

public import SarnakK.PrimeExpansion

/-!
# Passing between prime weights and finite prime samples

Above the norm cutoff no surviving prime divides the modulus.
For the finite sum we require the support condition on generators,
so no extra factor from the unit orbit occurs.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace SarnakK.Hecke
open NumberField SarnakK.ColourMatrix SarnakK.Frequency

variable {K : Type} [Field K] [NumberField K] {b : ℕ}
local notation "V" => mixedEmbedding.mixedSpace K

theorem primeWeight_one (W : C(V, ℂ)) {Q r : ℝ} (hQ : 0 < Q) (hb : 0 < b)
    (hcut : (b : ℝ) ^ Module.finrank ℚ K < r * Q ^ Module.finrank ℚ K)
    (hs : ∀ z, W z ≠ 0 → r ≤ mixedEmbedding.norm z) (p : PrimeElement K) :
    primeWeight (1 : MulChar (labelRing K b) ℂ) W Q p =
      (Real.log (Ideal.absNorm (primePlace p).asIdeal : ℝ) : ℂ) * W (Q⁻¹ • arch K p.val) := by
  by_cases hz : W (Q⁻¹ • arch K p.val) = 0
  · rw [primeWeight, hz, mul_zero, mul_zero]
  have hu : IsUnit (reduceLabel K b p.val) := by
    by_contra hn
    have hsmall : (Ideal.absNorm (primePlace p).asIdeal : ℝ) ≤
        (b : ℝ) ^ Module.finrank ℚ K := by
      exact_mod_cast small_nonunit p hb hn
    have hlarge := hs _ hz
    rw [norm_arch_scale hQ] at hlarge
    exact (hsmall.trans_lt hcut).not_ge ((le_div_iff₀ (pow_pos hQ _)).mp hlarge)
  rw [primeWeight, MulChar.one_apply hu, mul_one]

theorem primeWeight_one_tsum (W : C(V, ℂ)) {Q r : ℝ} (hQ : 0 < Q) (hb : 0 < b)
    (hcut : (b : ℝ) ^ Module.finrank ℚ K < r * Q ^ Module.finrank ℚ K)
    (hs : ∀ z, W z ≠ 0 → r ≤ mixedEmbedding.norm z) :
    (∑' p, primeWeight (1 : MulChar (labelRing K b) ℂ) W Q p) =
      ∑' p, primeWeight (1 : MulChar (labelRing K 1) ℂ) W Q p := by
  have hle : ((1 : ℕ) : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb
  have hc := (pow_le_pow_left₀ (Nat.cast_nonneg 1) hle (Module.finrank ℚ K)).trans_lt hcut
  refine tsum_congr fun p => ?_
  exact (primeWeight_one W hQ hb hcut hs p).trans
    (primeWeight_one W hQ Nat.zero_lt_one hc hs p).symm

theorem prime_samples {I : Type} [Fintype I]
    (η : MulChar (labelRing K b) ℂ) (W : C(V, ℂ)) (Q : ℝ)
    (l : I → 𝓞 K) (a : I → ℂ) (hprime : ∀ i, Prime (Ideal.span {l i}))
    (hinj : Function.Injective (fun i => Ideal.span ({l i} : Set (𝓞 K))))
    (hoff : ∀ p : PrimeElement K, p.val ∉ Set.range l → W (Q⁻¹ • arch K p.val) = 0)
    (ha : ∀ i, a i = (Real.log (Ideal.absNorm (Ideal.span {l i}) : ℝ) : ℂ) *
      W (Q⁻¹ • arch K (l i))) :
    (∑ i, a i * η (reduceLabel K b (l i))) = ∑' p, primeWeight η W Q p := by
  let f (i : I) : PrimeElement K := ⟨l i, hprime i⟩
  have hf : Function.Injective f := by
    intro i j h
    exact hinj (congrArg (fun p : PrimeElement K => (primePlace p).asIdeal) h)
  have hs : Function.support (primeWeight η W Q) ⊆ Set.range f := by
    intro p hp
    by_cases h : p.val ∈ Set.range l
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, Subtype.ext hi⟩
    · change primeWeight η W Q p ≠ 0 at hp
      exact (hp (by rw [primeWeight, hoff p h, mul_zero])).elim
  rw [← hf.tsum_eq hs, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha, primeWeight]
  exact mul_right_comm _ _ _

end SarnakK.Hecke
