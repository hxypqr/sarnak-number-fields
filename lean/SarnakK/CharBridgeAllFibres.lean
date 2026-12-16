module

public import SarnakK.CharBridgeOmitted

/-! # Summing the missing fibres with no relation between the modulus and the prime scale -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

variable {I : Type} {b : ℕ}

theorem generator_modes_full (χ : I → HeckeCharacter K) (f : I → ℝ → ℂ)
    {X R L : ℝ} (hX : 0 < X) (hL : 0 ≤ L) (hb : 0 < b)
    (hs : ∀ i x, f i x ≠ 0 → x ≤ R)
    (hbudget : ∀ y : ℝ, 0 < y → Summable (fun i => ‖f i y‖) ∧ (∑' i, ‖f i y‖) ≤ L)
    (g : PrimeElement K → ℂ) (hg : Summable g)
    (hf : ∀ p : HeightOneSpectrum (𝓞 K),
      let w := ∑' i, classTest (χ i) 1 (f i) X p
      w = generatorSum g p ∨
        (p.asIdeal ∣ Ideal.span {(b:𝓞 K)} ∧ generatorSum g p = 0)) :
    ∃ z : ℂ, HasSum (fun i => ∑' p, classTest (χ i) 1 (f i) X p) z ∧
      ‖(∑' x, g x) - z‖ ≤ L * ((dK:ℝ) * Real.log b) := by
  let w (p : HeightOneSpectrum (𝓞 K)) := ∑' i, classTest (χ i) 1 (f i) X p
  have hp := classTest_majorant χ f hX hbudget
  obtain ⟨S,hS⟩ := finite_prime_window K (R * X)
  have hz (p) (hn : p ∉ S) (i : I) : classTest (χ i) 1 (f i) X p = 0 := by
    have he : f i ((Ideal.absNorm p.asIdeal : ℝ) / X) = 0 := by
      by_contra h
      exact hn (hS p ((div_le_iff₀ hX).mp (hs i _ h)))
    simp [classTest,primeTest,he]
  have hzero (p) (hn : p ∉ S) : w p = 0 := by simp [w,hz p hn]
  have hw : Summable w := summable_of_ne_finset_zero hzero
  have ht := hasSum_sum (s := S) (f := fun p i => classTest (χ i) 1 (f i) X p)
    (a := w) (fun p _ => (hp p).1.hasSum)
  refine ⟨∑' p, w p,?_,?_⟩
  · rw [tsum_eq_sum hzero]
    exact ht.congr_fun (fun i => tsum_eq_sum (fun p hn => hz p hn i))
  let J : Ideal (𝓞 K) := Ideal.span {(b:𝓞 K)}
  have hJ : J ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hb.ne')
  have hsJ := sum_divisorLog hJ
  have hN : Real.log (Ideal.absNorm J:ℝ) = (dK:ℝ) * Real.log b := by
    rw [show J = Ideal.span {(b:𝓞 K)} from rfl, Ideal.absNorm_span_natCast,
      RingOfIntegers.rank,Nat.cast_pow,Real.log_pow]
  have hsum := ((generatorSum_total hg).sub hw.hasSum)
  have hsum' := hsJ.summable.mul_left L
  refine le_trans (hsum.norm_le_of_bounded hsum.summable.norm.hasSum (fun _ => le_rfl)) ?_
  rw [← hN,← hsJ.tsum_eq,← tsum_mul_left]
  refine Summable.tsum_le_tsum_of_inj (fun p => (p,0)) (fun _ _ h => congrArg Prod.fst h)
    (fun p _ => mul_nonneg hL (divisorLog_nonneg J p)) ?_
    hsum.summable.norm hsum'
  intro p
  change ‖generatorSum g p - w p‖ ≤ L * divisorLog J (p,0)
  rcases hf p with he | ⟨hd,he⟩
  · change w p = generatorSum g p at he
    rw [he,sub_self,norm_zero]
    exact mul_nonneg hL (divisorLog_nonneg _ _)
  · have he' : powerIdeal (p,0) ∣ J := by simpa only [powerIdeal,zero_add,pow_one] using hd
    rw [he,zero_sub,norm_neg,divisorLog,ite_eq_left he']
    exact (hp p).2

end SarnakK.Hecke