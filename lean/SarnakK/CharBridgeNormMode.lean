module

public import SarnakK.CharBridgePolar
public import SarnakK.ClassPole

/-! # An absolute norm modulation preserves the archimedean character laws -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

def normMode (t : ℝ) (φ : V → ℂ) (x : V) := φ x * normOsc t (mixedEmbedding.norm x)

theorem Angular.normMode {φ : V → ℂ} (hφ : Angular φ) (t : ℝ) :
    Angular (Hecke.normMode t φ) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [Hecke.normMode,hφ.one,map_one,normOsc,Complex.ofReal_one,Complex.one_cpow,mul_one]
  · intro x y hx hy
    have hx' : 0 < mixedEmbedding.norm x := lt_of_le_of_ne (mixedEmbedding.norm_nonneg x) hx.symm
    have hy' : 0 < mixedEmbedding.norm y := lt_of_le_of_ne (mixedEmbedding.norm_nonneg y) hy.symm
    unfold Hecke.normMode
    rw [hφ.mul _ _ hx hy,map_mul,normOsc_circle t (mul_pos hx' hy'),
      normOsc_circle t hx',normOsc_circle t hy',Real.log_mul hx hy,add_mul,Circle.exp_add,
      Circle.coe_mul]
    ac_rfl
  · intro x hx
    have hx' : 0 < mixedEmbedding.norm x := lt_of_le_of_ne (mixedEmbedding.norm_nonneg x) hx.symm
    rw [Hecke.normMode,norm_mul,hφ.unit _ hx,normOsc_circle t hx',Circle.norm_coe,one_mul]
  · intro x hx
    have h := ((mixedEmbedding.continuous_norm K).continuousAt (x := x)).log hx
    have hu : ContinuousAt (fun y : V =>
        (Circle.exp (Real.log (mixedEmbedding.norm y) * t) : ℂ)) x :=
      continuous_subtype_val.continuousAt.comp
        (Circle.exp.continuous.continuousAt.comp (h.mul continuousAt_const))
    refine (hφ.cont x hx).mul (hu.congr ?_)
    filter_upwards [(mixedEmbedding.continuous_norm K).continuousAt.eventually_ne hx] with y hy
    exact (normOsc_circle t (lt_of_le_of_ne (mixedEmbedding.norm_nonneg y) hy.symm)).symm

theorem normMode_unit (t : ℝ) (φ : V → ℂ) (e : (𝓞 K)ˣ) :
    normMode t φ (arch K e) = φ (arch K e) := by
  have he : mixedEmbedding.norm (arch K e) = 1 := mixedEmbedding.norm_unit e
  rw [normMode,he,normOsc,Complex.ofReal_one,Complex.one_cpow,mul_one]

end SarnakK.Hecke