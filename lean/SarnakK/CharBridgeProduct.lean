module

public import SarnakK.CharBridgeSift
public import SarnakK.LocalExtension
public import SarnakK.Arithmetic

/-!
# The twisted Liouville product identity

The squared numerator keeps exactly the same vanishing at ramified
places as the original coefficients. Squaring the primitive character
first would in general have a different ramification set.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain Filter Topology UniqueFactorizationMonoid
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K}

def idealSign (J : Ideal (𝓞 K)) : ℂ :=
  (-1 : ℂ) ^ (normalizedFactors J).card

theorem idealSign_principal {x : 𝓞 K} (hx : x ≠ 0) :
    idealSign (Ideal.span {x}) = (weight .liouville x : ℂ) := by
  simp [idealSign,weight,hx,principalFactors]

@[simp] theorem norm_idealSign (J : Ideal (𝓞 K)) : ‖idealSign J‖ = 1 := by
  simp [idealSign]

theorem idealSign_prime (p : HeightOneSpectrum (𝓞 K)) :
    idealSign p.asIdeal = -1 := by
  simp [idealSign, normalizedFactors_irreducible p.irreducible]

def signedTerm (χ : HeckeCharacter K) (s : ℂ) (J : Ideal (𝓞 K)) :=
  idealSign J * idealTerm χ s J

theorem signedTerm_mul (χ : HeckeCharacter K) (s : ℂ) (I J : Ideal (𝓞 K)) :
    signedTerm χ s (I * J) = signedTerm χ s I * signedTerm χ s J := by
  by_cases hi : I = 0
  · subst I
    simp [signedTerm,idealTerm_bot]
  by_cases hj : J = 0
  · subst J
    simp [signedTerm,idealTerm_bot]
  simp only [signedTerm,idealSign,normalizedFactors_mul hi hj,Multiset.card_add,pow_add,
    idealTerm_mul]
  ring

theorem coeff_norm_le_one (χ : HeckeCharacter K) (J : Ideal (𝓞 K)) : ‖coeff χ J‖ ≤ 1 := by
  by_cases h : J = ⊥
  · simp [coeff,h]
  simpa only [coeff_one J h,norm_one] using coeff_le_trivial χ J

theorem idealTerm_norm_le_one (χ : HeckeCharacter K) {s : ℂ} (hs : 0 ≤ s.re)
    (J : Ideal (𝓞 K)) : ‖idealTerm χ s J‖ ≤ 1 := by
  by_cases h : J = ⊥
  · simp [h,idealTerm_bot]
  have hn := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h)
  rw [idealTerm,norm_mul,Complex.norm_natCast_cpow_of_pos hn,Complex.neg_re]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn)
      (neg_nonpos.mpr hs))).trans (coeff_norm_le_one χ J)

def squareSeries (χ : HeckeCharacter K) (s : ℂ) : ℂ := ∑' J, (idealTerm χ s J)^2

theorem Regularized.signed_summable (D : Regularized χ) {s : ℂ} (hs : 1 < s.re) :
    Summable (signedTerm χ s) := by
  have h : Summable (idealTerm χ s) := (D.series s hs).summable
  exact h.norm.of_norm_bounded (fun J => by simp [signedTerm])

theorem Regularized.signed_product (D : Regularized χ) {s : ℂ} (hs : 1 < s.re) :
    (∑' J, signedTerm χ s J) * D.f s = squareSeries χ s := by
  have h : HasSum (idealTerm χ s) (D.f s) := D.series s hs
  have ht : idealTerm χ s ⊤ = 1 := by simp [idealTerm,coeff_top]
  have ha := D.signed_summable hs
  have hb : Summable (fun J => (idealTerm χ s J)^2) :=
    h.summable.norm.of_norm_bounded (fun J => by
      rw [norm_pow,sq]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (idealTerm_norm_le_one χ (by linarith : 0 ≤ s.re) J))
  let L := ∑' J, signedTerm χ s J
  let Q := squareSeries χ s
  have h₁ := sift_limit (by simp [signedTerm,idealTerm_bot])
    (by rw [signedTerm,ht]; simp [idealSign,← Ideal.one_eq_top]) ha
  have h₂ := sift_limit (idealTerm_bot χ s) ht h.summable
  have h₃ := sift_limit (by simp [idealTerm_bot]) (by simp [ht]) hb
  have he (S : Finset (HeightOneSpectrum (𝓞 K))) :
      ((∑' J, sift S (signedTerm χ s) J) * ∑' J, sift S (idealTerm χ s) J) * Q =
        (L * D.f s) * ∑' J, sift S (fun I => (idealTerm χ s I)^2) J := by
    rw [(sift_hasSum S (signedTerm_mul χ s) ha.hasSum).tsum_eq,
      (sift_hasSum S (idealTerm_mul χ s) h).tsum_eq,
      (sift_hasSum S (fun I J => by rw [idealTerm_mul,mul_pow]) hb.hasSum).tsum_eq]
    have hp : (∏ p ∈ S, (1 - signedTerm χ s p.asIdeal)) *
        (∏ p ∈ S, (1 - idealTerm χ s p.asIdeal)) =
          ∏ p ∈ S, (1 - (idealTerm χ s p.asIdeal)^2) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      rw [signedTerm,idealSign_prime]
      ring
    rw [← hp]
    dsimp [Q,squareSeries,L]
    ring
  have hlim := ((h₁.mul h₂).mul_const Q).congr' (Eventually.of_forall he)
  simpa only [one_mul,mul_one] using (tendsto_nhds_unique hlim (h₃.const_mul (L * D.f s))).symm

end SarnakK.Hecke
