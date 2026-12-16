module

public import SarnakK.AnalyticKJoin
public import SarnakK.AnalyticKCases

/-! # The pinned uncompleted equation and a single Dedekind identity -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Complex Set
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {χ : HeckeCharacter K} {t : ℝ}

theorem DedekindTheta.norm_completed (hz : DedekindTheta K) (ht : IdelicPower χ t) :
    ∃ (ε : ℂ) (Ξ : ℂ → ℂ), ‖ε‖ = 1 ∧ Differentiable ℂ Ξ ∧ QuadraticStrip Ξ ∧
      ∀ s : ℂ, 1 < s.re →
        Ξ s = completedSeries χ (normType K t) (conductorScale (1 : Ideal (𝓞 K))) (some t) s ∧
        Ξ (1-s) * ε = completedSeries χ⁻¹ (normType K t).dual
          (conductorScale (1 : Ideal (𝓞 K))) ((some t).map Neg.neg) s := by
  obtain ⟨c,d,ε,hε,he⟩ := hz.twist ht
  have hq := ht.conductor_one.scale_pos
  let T := thetaPair hq hε he
  have hk : T.k = 1 := rfl
  have h₀ : some t = none → IsStrongFEPair T := fun h => nomatch h
  refine ⟨ε⁻¹,thetaNumerator T (some t),by rw [norm_inv,hε,inv_one],
    thetaNumerator_entire T _,thetaNumerator_strip T _,fun s hs => ?_⟩
  have hp : T.symm.k < (s + twistShift (some t)).re := by
    rw [WeakFEPair.symm_k,hk,add_re,twistShift_re,add_zero]
    exact hs
  have hm : T.k < (s - twistShift (some t)).re := by
    rw [hk,sub_re,twistShift_re,sub_zero]
    exact hs
  constructor
  · rw [thetaNumerator_eq hk h₀ (.inr hs),← (T.hasMellin hm).2,completedSeries]
    exact congrArg (fun z => z * completionPoles (some t) s)
      (idealTheta_mellin χ (normType K t) hq (twistShift (some t)) c hs)
  have hl : (1-s).re < 0 := by rw [sub_re,one_re]; linarith
  have hshift : 1-s-twistShift (some t) = (T.k:ℂ) - (s+twistShift (some t)) := by
    rw [hk,ofReal_one]
    ring
  have hd := idealTheta_mellin χ⁻¹ (normType K t).dual hq (-twistShift (some t)) d hs
  rw [sub_neg_eq_add] at hd
  have hdual := (T.symm.hasMellin hp).2.symm.trans hd
  have hpol := completionPoles_reflection (some t) (1-s)
  rw [sub_sub_cancel] at hpol
  rw [thetaNumerator_eq hk h₀ (.inl hl),hshift,T.functional_equation,hdual,
    smul_eq_mul,completedSeries,hpol,show T.ε = ε from rfl]
  have hn := norm_ne_zero_iff.mp (by rw [hε]; exact one_ne_zero : ‖ε‖ ≠ 0)
  field_simp

theorem DedekindTheta.trivial (hz : DedekindTheta K) :
    ∃ (q : ℝ) (Ξ : ℂ → ℂ), 0 < q ∧ Differentiable ℂ Ξ ∧ ∀ s : ℂ, 1 < s.re →
      Ξ s = completedSeries (1 : HeckeCharacter K) (⟨0,0⟩ : InfinityType K) q (some 0) s := by
  obtain ⟨_,Ξ,_,hd,_,he⟩ := hz.norm_completed (trivial_idelic K)
  rw [normType_zero] at he
  exact ⟨_,Ξ,(trivial_idelic K).conductor_one.scale_pos,hd,fun s hs => (he s hs).1⟩

theorem NonNormEquation.with_norm (h : NonNormEquation K)
    (hz : ∀ {χ : HeckeCharacter K} {t : ℝ}, IdelicPower χ t →
      ∃ (ε : ℂ) (Ξ : ℂ → ℂ), ‖ε‖ = 1 ∧ Differentiable ℂ Ξ ∧ QuadraticStrip Ξ ∧
        ∀ s : ℂ, 1 < s.re →
          Ξ s = completedSeries χ (normType K t) (conductorScale (1 : Ideal (𝓞 K))) (some t) s ∧
          Ξ (1-s) * ε = completedSeries χ⁻¹ (normType K t).dual
            (conductorScale (1 : Ideal (𝓞 K))) ((some t).map Neg.neg) s) :
    CompletedHecke K := by
  intro χ
  by_cases ht : ∃ t, IdelicPower χ t
  · obtain ⟨t,ht⟩ := ht
    obtain ⟨ε,Ξ,hε,hd,hg,he⟩ := hz ht
    refine ⟨normType K t,1,ε,some t,Ξ,ht.parameters,ht.conductor_one,hε,?_,hd,hg,he⟩
    intro u hu
    exact Option.some.inj hu ▸ ht
  have hn : ∀ u, ¬IdelicPower χ⁻¹ u := by
    intro u hu
    have hi := hu.inverse
    rw [inv_inv] at hi
    exact ht ⟨-u,hi⟩
  obtain ⟨P,f,ε,L,hP,hf,hε,hq,hd,hs,hg,he⟩ := h χ (not_exists.mp ht)
  obtain ⟨_,_,_,R,_,_,_,_,hd',hs',hg',_⟩ := h χ⁻¹ hn
  have hε' : ε ≠ 0 := norm_ne_zero_iff.mp (by rw [hε]; exact one_ne_zero)
  have href (z : ℂ) (hz : 1 < z.re) :
      P.reflected (conductorScale f) ε R (1-z) * ε =
        completedSeries χ⁻¹ P.dual (conductorScale f) (none.map Neg.neg) z := by
    rw [InfinityType.reflected,sub_sub_cancel,div_mul_cancel₀ _ hε',
      InfinityType.complete,completedSeries,(hs' z hz).tsum_eq]
    simp [completionPoles]
  have hglue (z : ℂ) (hz : z.re < 0) :
      P.decomplete (conductorScale f) (P.reflected (conductorScale f) ε R) z = L z := by
    have hh := href (1-z) (by rw [sub_re,one_re]; linarith)
    rw [sub_sub_cancel] at hh
    rw [InfinityType.decomplete_left (ρ:=none) hq hε hh,he z hz,completionPoles,mul_one]
  refine ⟨P,f,ε,none,P.joined (conductorScale f) ε L R,hP,hf,hε,
    (fun _ h => nomatch h),InfinityType.joined_entire hq hd hd' hglue,
    P.joined_strip hq hε hg hg',fun z hz => ?_⟩
  constructor
  · rw [InfinityType.joined,ite_eq_left (by linarith),InfinityType.complete,
      completedSeries,(hs z hz).tsum_eq,completionPoles,mul_one]
  rw [InfinityType.joined,ite_eq_right (by rw [sub_re,one_re]; linarith)]
  exact href z hz

theorem NonNormEquation.completed (h : NonNormEquation K) (hz : DedekindTheta K) :
    CompletedHecke K := h.with_norm (fun ht => hz.norm_completed ht)

end SarnakK.Hecke
