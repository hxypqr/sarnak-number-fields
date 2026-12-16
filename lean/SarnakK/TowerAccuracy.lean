module

public import SarnakK.TowerCutoffs

/-!
# The directional accuracy and the rounding net at variable mass
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter Topology MeasureTheory Hecke PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators


variable {R : ℝ} {a H ε : ℕ → ℝ}

theorem accuracy_rate (ha : ∀ m, 0 < a m) (hH : ∀ m, 0 < H m)
    (hR : 0 < R) (he : ∀ m, 0 < ε m)
    (ha' : RealTowerBound a) (hH' : RealTowerBound H)
    (he' : RealTowerBound (fun m => (ε m)⁻¹)) :
    ∃ η t : ℕ → ℝ, (∀ m, 0 < η m) ∧ (∀ m, η m ≤ 4) ∧ (∀ m, 0 < t m) ∧
      RealTowerBound (fun m => (η m)⁻¹) ∧ RealTowerBound (fun m => (t m)⁻¹) ∧
      (∀ m, (a m*(η m+2*η m)*R)^2 ≤ ε m^2) ∧
      (∀ m, R^2*(H m^2*t m) ≤ ε m^2) := by
  let η (m) := min 1 (ε m/(3*a m*R))
  let t (m) := ε m^2/(R^2*H m^2)
  have hp (m) : 0 < 3*a m*R := by have := ha m; positivity
  have hq (m) : 0 < R^2*H m^2 := by have := hH m; positivity
  have hn (m) : 0 < η m := lt_min zero_lt_one (div_pos (he m) (hp m))
  refine ⟨η,t,hn,fun m => (min_le_left _ _).trans (by norm_num),
    fun m => div_pos (sq_pos_of_pos (he m)) (hq m),?_,?_,?_,?_⟩
  · exact (RealTowerBound.const (1:ℝ)⁻¹).inv_min (he'.inv_quotient
      (((RealTowerBound.const 3).mul ha' (fun m => (ha m).le)).mul
        (.const R) (fun _ => hR.le)) (fun m => (hp m).le))
  · exact (he'.inv_power (fun m => (he m).le) 2).inv_quotient
      ((RealTowerBound.const (R^2)).mul (hH'.pow (fun m => (hH m).le) 2)
        (fun _ => sq_nonneg _)) (fun m => (hq m).le)
  · intro m
    have ht := (le_div_iff₀ (hp m)).mp
      (show η m ≤ ε m/(3*a m*R) from min_le_right _ _)
    exact pow_le_pow_left₀ (by have := ha m; have := hn m; positivity)
      (by linarith only [ht]) _
  intro m
  have := hH m
  unfold t
  exact le_of_eq (by field_simp)

end SarnakK.PrimeTransfer
