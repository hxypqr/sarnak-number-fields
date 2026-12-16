module

public import SarnakK.KaiKResidueGeoDefs
public import SarnakK.RowSignBallBody
public import SarnakK.RowEnclosure

/-! # Archimedean coordinates after a change of unit -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan.Residue
open NumberField Filter PrimeTransfer OrdinaryLaw Hecke MeasureTheory ColourMatrix Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "R" => 𝓞 K
local notation "V" => mixedEmbedding.mixedSpace K
local notation "J" => Fin (Module.finrank ℚ K)

variable {F : mixedEmbedding.mixedSpace K →L[ℝ] (Fin (Module.finrank ℚ K) → ℝ)}
    {G : (Fin (Module.finrank ℚ K) → ℝ) →L[ℝ] mixedEmbedding.mixedSpace K}
    {e : Coordinates K} {u : (𝓞 K)ˣ}

theorem geo_inverse (h : ∀ t, F (G t) = t) (x : V) : G (F x) = x := by
  have hd : Module.finrank ℝ (J → ℝ) = Module.finrank ℝ V := by
    rw [Module.finrank_pi,Fintype.card_fin,mixedEmbedding.finrank]
  have hi : Function.Injective G.toLinearMap := Function.LeftInverse.injective
    (show Function.LeftInverse F G.toLinearMap from h)
  obtain ⟨t,ht⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi x
  change G t = x at ht
  rw [← ht,h]

def unitChart (F : V →L[ℝ] (J → ℝ)) (u : Rˣ) : V →L[ℝ] (J → ℝ) :=
  F.comp (ContinuousLinearMap.mul ℝ V (arch K (↑u⁻¹)))

theorem unitChart_apply (hF : ∀ n, F (arch K n) = rawTime e n) (u : Rˣ) (x : R) :
    unitChart F u (arch K (x*u.val)) = rawTime e x := by
  change F (arch K (↑u⁻¹) * arch K (x*u.val)) = _
  rw [← map_mul,mul_left_comm,Units.inv_mul,mul_one,hF]

theorem unitChart_norm (F : V →L[ℝ] (J → ℝ)) (u : Rˣ) :
    ‖unitChart F u‖ ≤ ‖F‖ * ‖arch K (↑u⁻¹)‖ := by
  refine (unitChart F u).opNorm_le_bound (by positivity) (fun x => ?_)
  change ‖F (arch K (↑u⁻¹) * x)‖ ≤ _
  rw [mul_assoc]
  exact (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))

theorem unitChart_inverse (h : ∀ t, F (G t) = t) (u : Rˣ) (x : V) :
    ‖x‖ ≤ ‖arch K u.val‖ * (‖G‖ * ‖unitChart F u x‖) := by
  have he : arch K u.val * G (unitChart F u x) = x := by
    change arch K u.val * G (F (arch K (↑u⁻¹) * x)) = x
    rw [geo_inverse h,← mul_assoc,← map_mul,Units.mul_inv,map_one,one_mul]
  exact (le_of_eq (congrArg norm he.symm)).trans ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (G.le_opNorm _) (norm_nonneg _)))

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
