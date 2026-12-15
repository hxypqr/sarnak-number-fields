module

public import SarnakK.PrincipalExtension

/-!
# Representatives of arbitrary integral ideals

Use the same finite product of local uniformizer idèles for every
character unramified on the prime divisors of the ideal. At a principal
ideal the diagonal correction then computes the coefficient from the
original character on the open subgroup.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

private theorem uniformizer_values (v : HeightOneSpectrum (𝓞 K)) (a : (v.adicCompletion K)ˣ)
    (ha : Valued.v (a : v.adicCompletion K) = WithZero.exp (-1 : ℤ))
    (w : HeightOneSpectrum (𝓞 K)) :
    Valued.v ((IdeleGroup.ofAdicCompletion (𝓞 K) K v a).val.2 w) =
      WithZero.exp (-FractionalIdeal.count K w v.asIdeal) := by
  let := Classical.decEq (HeightOneSpectrum (𝓞 K))
  change Valued.v (Pi.mulSingle (M := fun t : HeightOneSpectrum (𝓞 K) => t.adicCompletion K)
    v (a : v.adicCompletion K) w) = _
  by_cases h : w = v
  · subst w
    rw [Pi.mulSingle_eq_same,ha,FractionalIdeal.count_self]
  · rw [Pi.mulSingle_eq_of_ne h,map_one,FractionalIdeal.count_maximal_coprime K w (Ne.symm h),
      neg_zero,WithZero.exp_zero]

theorem idele_of_ideal (J : Ideal (𝓞 K)) : J ≠ ⊥ → ∃ d : IdeleGroup (𝓞 K) K,
    d.val.1 = 1 ∧
    (∀ w : HeightOneSpectrum (𝓞 K), ¬ w.asIdeal ∣ J → d.val.2 w = 1) ∧
    (∀ w : HeightOneSpectrum (𝓞 K), Valued.v (d.val.2 w) =
      WithZero.exp (-FractionalIdeal.count K w J)) ∧
    ∀ ψ : HeckeCharacter K, (∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ J → IsUnramifiedAt ψ v) →
      coeff ψ J = (ψ (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K) d) : ℂ) := by
  refine induction_on_prime J ?_ ?_ ?_
  · exact fun h => (h rfl).elim
  · intro u hu _
    obtain rfl : u = ⊤ := by simpa using hu
    refine ⟨1,rfl,fun _ _ => rfl,?_,?_⟩
    · intro w
      change Valued.v (1 : w.adicCompletion K) = _
      rw [map_one,FractionalIdeal.coeIdeal_top,FractionalIdeal.count_one,neg_zero,WithZero.exp_zero]
    · intro ψ _
      rw [coeff_top,map_one,map_one,Circle.coe_one]
  · intro L p hL hp ih _
    let v : HeightOneSpectrum (𝓞 K) := ⟨p,Ideal.isPrime_of_prime hp,hp.ne_zero⟩
    obtain ⟨a,ha⟩ := local_uniformizer v
    let c := IdeleGroup.ofAdicCompletion (𝓞 K) K v a
    obtain ⟨d,harch,hs,hv,he⟩ := ih hL
    refine ⟨c*d,?_,?_,?_,?_⟩
    · change (1 : InfiniteAdeleRing K) * d.val.1 = 1
      rw [one_mul,harch]
    · intro w hw
      have hne : w ≠ v := by
        rintro rfl
        exact hw (dvd_mul_right _ _)
      let := Classical.decEq (HeightOneSpectrum (𝓞 K))
      have hcw : c.val.2 w = 1 := by
        change Pi.mulSingle (M := fun t : HeightOneSpectrum (𝓞 K) => t.adicCompletion K)
          v (a : v.adicCompletion K) w = 1
        rw [Pi.mulSingle_eq_of_ne hne]
      change c.val.2 w * d.val.2 w = 1
      rw [hcw,one_mul]
      exact hs w (fun hl => hw (dvd_mul_of_dvd_right hl _))
    · intro w
      have hcw : Valued.v (c.val.2 w) = WithZero.exp (-FractionalIdeal.count K w p) :=
        uniformizer_values v a ha w
      have hp' : (p : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
        FractionalIdeal.coeIdeal_ne_zero.mpr hp.ne_zero
      have hL' : (L : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
        FractionalIdeal.coeIdeal_ne_zero.mpr hL
      change Valued.v (c.val.2 w * d.val.2 w) = _
      rw [map_mul,hcw,hv,FractionalIdeal.coeIdeal_mul,FractionalIdeal.count_mul K w hp' hL',
        neg_add,WithZero.exp_add]
    · intro ψ hψ
      have hψv : IsUnramifiedAt ψ v := hψ v (dvd_mul_right _ _)
      have hψL : ∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal ∣ L → IsUnramifiedAt ψ w :=
        fun w hw => hψ w (dvd_mul_of_dvd_right hw _)
      have hc : coeff ψ p = (ψ (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup (𝓞 K) K) c) : ℂ) :=
        (coeff_prime ψ v).trans (primeValue_uniformizer ψ v hψv a ha)
      rw [coeff_mul,hc,he ψ hψL,map_mul,map_mul,Circle.coe_mul]

theorem coeff_generator (χ : finiteUnits K →ₜ* Circle)
    (ψ : HeckeCharacter K) (he : ∀ u : finiteUnits K,
      ψ (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K) u) = χ u)
    (x : 𝓞 K) (hx : x ≠ 0)
    (hu : ∀ v : HeightOneSpectrum (𝓞 K), x ∈ v.asIdeal → IsUnramifiedAt ψ v) :
    ∃ u : finiteUnits K, (u.val * diagonalInteger x hx).val.1 = 1 ∧
      (∀ w : HeightOneSpectrum (𝓞 K), x ∉ w.asIdeal → (u.val * diagonalInteger x hx).val.2 w = 1) ∧
      coeff ψ (Ideal.span {x}) = (χ u : ℂ) := by
  let J : Ideal (𝓞 K) := Ideal.span {x}
  have hJ : J ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx
  have hd (v : HeightOneSpectrum (𝓞 K)) (h : v.asIdeal ∣ J) : x ∈ v.asIdeal :=
    (Ideal.span_singleton_le_iff_mem _).mp (Ideal.le_of_dvd h)
  obtain ⟨d,harch,hs,hv,hψ⟩ := idele_of_ideal J hJ
  have hm : d / diagonalInteger x hx ∈ finiteUnits K := by
    apply div_mem_finiteUnits
    intro w
    rw [hv,place_diagonalInteger,FractionalIdeal.count_coe K w hJ,w.intValuation_if_neg hx]
  let u : finiteUnits K := ⟨_,hm⟩
  have hmul : u.val * diagonalInteger x hx = d := div_mul_cancel _ _
  refine ⟨u,?_,?_,?_⟩
  · rw [hmul]
    exact harch
  · intro w hw
    rw [hmul]
    exact hs w (fun h => hw (hd w h))
  · let P := IdeleGroup.principalSubgroup (𝓞 K) K
    let q := QuotientGroup.mk' P
    have ht : q (diagonalInteger x hx) = 1 :=
      (QuotientGroup.eq_one_iff (N := P) _).mpr
        ⟨Units.mk0 (x : K) (RingOfIntegers.coe_ne_zero_iff.mpr hx),rfl⟩
    have hq : q d = q u := by
      rw [← hmul,map_mul,ht]
      exact mul_one (q u)
    refine (hψ ψ (fun w hw => hu w (hd w hw))).trans ?_
    exact congrArg (fun z : Circle => (z : ℂ)) ((congrArg ψ hq).trans (he u))

end SarnakK.Hecke
