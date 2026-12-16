module

public import SarnakK.AnalyticKFlow

/-! # Translation of the full theta sum by a norm character -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Complex
open scoped Classical Convolution

variable {K : Type} [Field K] [NumberField K]

theorem normType_dual (t : ℝ) : (normType K t).dual = normType K (-t) := by
  simp [normType,InfinityType.dual,Pi.neg_def]

theorem normType_zero : normType K 0 = ⟨0,0⟩ := by
  simp [normType]
  rfl

theorem normType_heatAt (t : ℝ) (v : InfinitePlace K) :
    (normType K t).heatAt v =
      mellinTilt (-((t:ℂ)*I)) ((⟨0,0⟩ : InfinityType K).heatAt v) := by
  unfold InfinityType.heatAt
  by_cases hv : v.IsReal <;>
    simp [normType,InfinityType.offset,hv,mellinTilt_convolution,mellinTilt_weight]

theorem normType_heatList (t : ℝ) (l : List (InfinitePlace K)) :
    (normType K t).heatList l =
      mellinTilt (-((t:ℂ)*I)) ((⟨0,0⟩ : InfinityType K).heatList l) := by
  induction l with
  | nil =>
    funext y
    simp [InfinityType.heatList,mellinTilt]
  | cons v l ih =>
    cases l with
    | nil => simp only [InfinityType.heatList,normType_heatAt]
    | cons w l =>
      rw [InfinityType.heatList,InfinityType.heatList,mellinTilt_convolution,normType_heatAt,ih]

theorem normType_heat (t : ℝ) : (normType K t).heat =
    mellinTilt (-((t:ℂ)*I)) ((⟨0,0⟩ : InfinityType K).heat) :=
  normType_heatList t _

/-- The conductor contributes a unit scalar to the norm-twisted kernel. -/
def twistScalar (q t : ℝ) : ℂ := exp ((t:ℂ)*I * (Real.log q:ℂ) / 2)

theorem twistScalar_norm (q t : ℝ) : ‖twistScalar q t‖ = 1 := by
  simp [twistScalar,norm_exp]

theorem twistScalar_neg (q t : ℝ) : twistScalar q (-t) = (twistScalar q t)⁻¹ := by
  simp only [twistScalar,ofReal_neg,neg_mul,neg_div,exp_neg]

variable {χ : HeckeCharacter K} {t : ℝ}

theorem IdelicPower.shifted_heat (h : IdelicPower χ t) (q x : ℝ) :
    mellinTilt ((t:ℂ)*I) (idealHeat χ (normType K t) q) x =
      twistScalar q t * idealHeat (1 : HeckeCharacter K) ⟨0,0⟩ q x := by
  rw [mellinTilt,idealHeat,idealHeat,← tsum_mul_left,← tsum_mul_left]
  refine tsum_congr fun J => ?_
  by_cases hj : J = ⊥
  · simp [hj,coeff]
  have hn : (Ideal.absNorm J : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hj)
  rw [h.coefficient J hj,(trivial_idelic K).coefficient J hj,ofReal_zero,zero_mul,cpow_zero,
    one_mul,normType_heat,mellinTilt,cpow_def_of_ne_zero hn,twistScalar,
    ← mul_assoc,← mul_assoc,← exp_add,← exp_add]
  congr 2
  rw [ofReal_add,logDilation,ofReal_sub,ofReal_div,ofReal_ofNat,
    ofReal_log (Nat.cast_nonneg _),ofReal_natCast]
  ring

theorem IdelicPower.shifted_theta (h : IdelicPower χ t) (q : ℝ) (c : ℂ) (x : ℝ) :
    idealTheta χ (normType K t) q ((t:ℂ)*I) (twistScalar q t * c) x =
      twistScalar q t * idealTheta (1 : HeckeCharacter K) ⟨0,0⟩ q 0 c x := by
  rw [idealTheta,h.shifted_heat,idealTheta,mul_add]
  simp [mellinTilt]

end SarnakK.Hecke
