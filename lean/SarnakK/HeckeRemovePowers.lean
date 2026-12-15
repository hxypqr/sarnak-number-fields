module

public import SarnakK.HeckeHigher

/-! # Removing the higher powers with a constant uniform in the character -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private def pairIndex (q : PrimeIndex K) : PrimeIndex K × Fin 2 :=
  (halfIndex q,⟨q.2 % 2,by omega⟩)

private theorem pairIndex_inj : Function.Injective (pairIndex (K := K)) := by
  rintro ⟨p,n⟩ ⟨q,m⟩ h
  have hp : p = q := congrArg (fun x : PrimeIndex K × Fin 2 => x.1.1) h
  have h₁ : n / 2 = m / 2 := congrArg (fun x : PrimeIndex K × Fin 2 => x.1.2) h
  have h₂ : n % 2 = m % 2 := congrArg (fun x : PrimeIndex K × Fin 2 => x.2.val) h
  exact Prod.ext hp (show n = m by omega)

private theorem high_inj : Function.Injective (high (K := K)) := by
  rintro ⟨p,n⟩ ⟨q,m⟩ h
  have hp : p = q := congrArg Prod.fst h
  have hn : n+1 = m+1 := congrArg Prod.snd h
  exact Prod.ext hp (Nat.succ.inj hn)

theorem split_power_tsum {F : PrimeIndex K → ℂ} {z : ℂ} (hz : HasSum F z) :
    z - (∑' p : HeightOneSpectrum (𝓞 K), F (p,0)) =
      ∑' q : PrimeIndex K, F (high q) := by
  have h₀ : Summable (fun p : HeightOneSpectrum (𝓞 K) => F (p,0)) :=
    hz.summable.comp_injective (i := fun p => (p,0)) (fun _ _ h => congrArg Prod.fst h)
  have ht : Summable (fun q : PrimeIndex K => F (q.1,q.2+1)) :=
    hz.summable.comp_injective high_inj
  have he := hz.tsum_eq.symm.trans hz.summable.tsum_prod
  simp_rw [(hz.summable.prod_factor _).tsum_eq_zero_add] at he
  rw [he, h₀.tsum_add ht.prod, add_sub_cancel_left]
  exact ht.tsum_prod.symm

theorem drop_higher (H : Hypothesis K) {θ : ℝ} (hθ : 1/2 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (χ : HeckeCharacter K) (f : ℝ → ℂ) (X R B : ℝ),
      0 < X → 0 < R → 0 ≤ B → (∀ x, 0 < x → ‖f x‖ ≤ B) → (∀ x, R < x → f x = 0) →
      ∀ z, HasSum (smoothTerm χ f X) z →
        ‖z - (∑' p : HeightOneSpectrum (𝓞 K), smoothTerm χ f X (p,0))‖ ≤
          C * (B * (R*X)^θ) := by
  obtain ⟨D⟩ := regularize H (1 : HeckeCharacter K)
  let s := ((2*θ : ℝ) : ℂ)
  have hsum := (D.prime_power_series s (by change 1 < 2*θ; linarith)).summable.norm
  let G := fun x : PrimeIndex K × Fin 2 => ‖powerTerm (1 : HeckeCharacter K) s x.1‖
  have hG : Summable G := by
    have hf : Summable (fun _ : Fin 2 => (1 : ℝ)) := summable_fintype _
    simpa only [G, mul_one] using
      hsum.mul_of_nonneg hf (fun _ => norm_nonneg _) (fun _ => zero_le_one)
  refine ⟨∑' x, G x, tsum_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro χ f X R B hX hR hB hb hs z hz
  have ht : Summable (fun q : PrimeIndex K => smoothTerm χ f X (high q)) :=
    hz.summable.comp_injective high_inj
  rw [split_power_tsum hz, ← hG.tsum_mul_right]
  refine (norm_tsum_le_tsum_norm ht.norm).trans ?_
  exact Summable.tsum_le_tsum_of_inj pairIndex pairIndex_inj
    (fun _ _ => mul_nonneg (norm_nonneg _) (by positivity))
    (high_pointwise (θ := θ) hX hR hB (by linarith) χ f hb hs)
    ht.norm (hG.mul_right _)

end SarnakK.Hecke
