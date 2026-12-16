module

public import SarnakK.MarkWaveRescale
public import SarnakK.MarkWavePolynomial

/-!
# Integer dilation preserves the degree of the group laws
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Malcev Lifting
open scoped Classical BigOperators

theorem dilation_tower {s b t : ℕ → ℕ} (hs : TowerBound s) (hb : TowerBound b)
    (ht : TowerBound t) : TowerBound (fun n => dilationCost (s n) (b n) (t n)) :=
  hb.mul (variable_power ht (hs.add (TowerBound.const 1)))

namespace Lifting

variable {G : Type} [Group G] {I : Type} {s b t : ℕ} {X Y : G → I → ℝ}

theorem CoordinateLaws.dilate (h : CoordinateLaws s b X) (ht : 0 < t)
    (he : ∀ x i, Y x i = X x i / t) : CoordinateLaws s (dilationCost s b t) Y := by
  have ht' : (t:ℝ) ≠ 0 := by positivity
  have h₁ (x : G) : (fun i => (t:ℝ)*Y x i) = X x := by
    funext i
    rw [he,mul_div_cancel₀ _ ht']
  refine ⟨?_,fun i => ?_⟩
  · funext i
    rw [he,h.zero,Pi.zero_apply,zero_div]
  obtain ⟨⟨p,hp,ha⟩,⟨q,hq,hb⟩⟩ := h.formula i
  refine ⟨⟨_,dilate_size hp ht,?_⟩,⟨_,dilate_size hq ht,?_⟩⟩
  · intro x
    rw [he,ha,eval_dilate,h₁]
  intro x y
  have h₂ : (fun i => (t:ℝ)*Sum.elim (Y x) (Y y) i) = Sum.elim (X x) (X y) := by
    funext j
    rcases j with j|j
    · exact congrFun (h₁ x) j
    exact congrFun (h₁ y) j
  rw [he,hb,eval_dilate,h₂]

def rescaleEquiv (I : Type) (ht : 0 < t) : (I → ℝ) ≃ (I → ℝ) where
  toFun x i := x i / t
  invFun x i := (t:ℝ)*x i
  left_inv x := funext fun i => mul_div_cancel₀ _ (by positivity)
  right_inv x := funext fun i => mul_div_cancel_left₀ _ (by positivity)

theorem rescale_norm [Fintype I] (ht : 0 < t) (x : I → ℝ) :
    ‖rescaleEquiv I ht x‖ = ‖x‖ / t := by
  have he : rescaleEquiv I ht x = (t:ℝ)⁻¹ • x := by
    funext i
    change x i / t = (t:ℝ)⁻¹ * x i
    rw [div_eq_inv_mul]
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity),← div_eq_inv_mul]

end Lifting
end SarnakK.PrimeTransfer.MarkWave
