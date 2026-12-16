module

public import SarnakK.CharBridgeConvexity
public import SarnakK.CharBridgeContinuation

/-! # Testing idèlic characters on archimedean one-parameter subgroups -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K


open NormedSpace

/-- Lift through the isomorphism of infinite adèles with the mixed space,
leaving the finite idèle identically one. -/
def flowUnit (z : V) (r : ℝ) : finiteUnits K :=
  let ξ := (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
  let a := Units.map ξ.toMonoidHom (isUnit_exp (r • z)).unit
  ⟨MulEquiv.prodUnits.symm (a,1), fun v => map_one (Valued.v (R := v.adicCompletion K))⟩

theorem flowUnit_ray (z : V) (r : ℝ) (b : ℕ) : flowUnit z r ∈ rayKernel K b := by
  refine (mem_rayKernel _ _).mpr fun v _ => ?_
  change Valued.v ((1 : v.adicCompletion K) - 1) ≤ _
  rw [sub_self,map_zero]
  exact zero_le

theorem flowUnit_projection (z : V) (r : ℝ) :
    Angular.projection K (flowUnit z r) = exp (r • z) :=
  (InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply _

def HasFrequency (χ : HeckeCharacter K) (z : V) (a : ℝ) : Prop :=
  ∀ r : ℝ, χ (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)
    (flowUnit z r).val) = Circle.exp (r*a)

theorem HasFrequency.bound {χ : HeckeCharacter K} {z : V} {a M : ℝ} {b : ℕ} {φ : V → ℂ}
    (h : HasFrequency χ z a) (hz : ‖z‖ ≤ 1)
    (hr : MatchesRay b φ χ) (hM : ArchHeight φ M) : |a| ≤ M := by
  obtain ⟨t,ht,ht'⟩ := hM _ hz
  have he (r : ℝ) : Circle.exp (r*(a+t)) = 1 := by
    have he := hr _ (flowUnit_ray z r b)
    rw [h r,flowUnit_projection,ht'] at he
    rw [mul_add,Circle.exp_add]
    apply Circle.ext
    rw [Circle.coe_mul,he,inv_mul_cancel₀ (Circle.coe_ne_zero _),Circle.coe_one]
  have ha : a+t = 0 := by
    by_contra hne
    have hp := he (Real.pi / (a+t))
    rw [div_mul_cancel₀ _ hne] at hp
    have hf := congrArg (fun z : Circle => (z : ℂ)) hp
    norm_num [Circle.coe_exp,Complex.exp_pi_mul_I] at hf
  rw [show a = -t by linarith,abs_neg]
  exact ht

end SarnakK.Hecke