module

public import SarnakK.CharBridgePeriod

/-! # Polar decomposition of continuous characters of the mixed unit group -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField NumberField.mixedEmbedding Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

theorem real_wave (f : C(ℝ,Circle)) (h₀ : f 0 = 1)
    (hm : ∀ x y : ℝ, f (x+y) = f x * f y) :
    ∃ t : ℝ, ∀ x : ℝ, f x = Circle.exp (x*t) := by
  obtain ⟨F,⟨hF,hf⟩,uniq⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    f 0 0 (Circle.exp_zero.trans h₀.symm)
  have h (x : ℝ) : Circle.exp (F x) = f x := congrFun hf x
  have hadd (x y : ℝ) : F (x+y) = F x + F y := by
    let g : C(ℝ,ℝ) := ⟨fun z => F (z+y) - F y, by fun_prop⟩
    have he : g = F := by
      refine uniq g ⟨by simp [g],funext fun z => ?_⟩
      change Circle.exp (F (z+y)-F y) = f z
      rw [Circle.exp_sub,h,h,hm,mul_div_cancel_right]
    have ha : F (x+y)-F y = F x := DFunLike.congr_fun he x
    exact sub_eq_iff_eq_add.mp ha
  let A : ℝ →+ ℝ := ⟨⟨F,hF⟩,hadd⟩
  have hl (x : ℝ) : F x = x * F 1 := by
    have hp := (A.toRealLinearMap F.continuous).map_smul x (1:ℝ)
    rw [smul_eq_mul,mul_one,smul_eq_mul] at hp
    exact hp
  exact ⟨F 1,fun x => (h x).symm.trans (congrArg Circle.exp (hl x))⟩

def positiveRay (K : Type) [Field K] [NumberField K] (x : ℝ) :
    (mixedSpace K)ˣ :=
  ⟨Real.exp x • (1:mixedSpace K),Real.exp (-x) • (1:mixedSpace K),
    by rw [smul_mul_assoc,mul_smul_comm,smul_smul,← Real.exp_add,add_neg_cancel,
      Real.exp_zero,one_smul,mul_one],
    by rw [smul_mul_assoc,mul_smul_comm,smul_smul,← Real.exp_add,neg_add_cancel,
      Real.exp_zero,one_smul,mul_one]⟩

theorem positiveRay_continuous (K : Type) [Field K] [NumberField K] :
    Continuous (positiveRay K) := by
  apply (Units.isOpenEmbedding_val (R:=mixedSpace K)).isEmbedding.continuous_iff.mpr
  exact Real.continuous_exp.smul continuous_const

theorem positiveRay_add (x y : ℝ) :
    positiveRay K (x+y) = positiveRay K x * positiveRay K y := by
  apply Units.ext
  change Real.exp (x+y) • (1:V) = (Real.exp x • (1:V)) * (Real.exp y • (1:V))
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,Real.exp_add,mul_one]

theorem ray_wave (γ : Vˣ →ₜ* Circle) :
    ∃ t : ℝ, ∀ x : ℝ, γ (positiveRay K x) = Circle.exp (x*t) := by
  have h : positiveRay K 0 = 1 := by
    apply Units.ext
    change Real.exp 0 • (1:V) = 1
    rw [Real.exp_zero,one_smul]
  exact real_wave ⟨fun x => γ (positiveRay K x),γ.continuous.comp (positiveRay_continuous K)⟩
    (show γ (positiveRay K 0) = 1 by rw [h,map_one])
    (fun x y => (congrArg γ (positiveRay_add x y)).trans (map_mul γ _ _))

end SarnakK.PrimeTransfer
