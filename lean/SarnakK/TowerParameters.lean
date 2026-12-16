module

public import SarnakK.TowerCosts

/-!
# Explicit terminal amplification parameters with controlled growth
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

open Amplification
variable {K : Type} [Field K] [NumberField K]
    {J : ℕ} {B R : ℝ} {η : ℕ → ℝ}

structure ControlledParameters (d : ∀ m, Parameters J B R (η m)) : Prop where
  time : RealTowerBound (fun m => (d m).t⁻¹)
  precision : RealTowerBound (fun m => (d m).δ⁻¹)
  depth : TowerBound (fun m => (d m).N)

set_option maxHeartbeats 1400000 in
theorem controlled_parameters (hJ : 2 ≤ J) (hB : 0 < B) (hR : 0 < R)
    (hη : ∀ m, 0 < η m) (hu : RealTowerBound (fun m => (η m)⁻¹)) :
    ∃ d : ∀ m, Parameters J B R (η m), ControlledParameters d := by
  have hj : (2:ℝ) ≤ J := by exact_mod_cast hJ
  have hj' : 0 < (J:ℝ) := by linarith
  let t := 1/(4*(J:ℝ))
  let C := (2:ℝ)^J*B*2^J
  let E := (t^2/(200*(((2*J:ℕ):ℝ)+1)))^(2*J+1)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/8 := one_div_le_one_div_of_le (by norm_num)
    (show (8:ℝ) ≤ 4*J by linarith)
  have hC : 0 < C := by unfold C; positivity
  have hE : 0 < E := by unfold E; positivity
  let δ (m : ℕ) := min 1 (min (E/C) (η m/R/B)) / 2
  have hd (m) : 0 < δ m := by
    have := hη m
    unfold δ
    positivity
  have hex (m) : ∃ d : Parameters J B R (η m),
      d.t = t ∧ d.δ = δ m ∧ d.N = ⌈((δ m)⁻¹)^5⌉₊ := by
    have h := hd m
    have hz : δ m < min 1 (min (E/C) (η m/R/B)) :=
      half_lt_self (by have := hη m; positivity)
    obtain ⟨hle,h₁,h₂⟩ := (show δ m < 1 ∧ δ m < E/C ∧ δ m < η m/R/B by
      simpa only [lt_min_iff] using hz)
    refine ⟨⟨t,δ m,⌈((δ m)⁻¹)^5⌉₊,ht,ht',h,hle.le,?_,?_,?_,?_⟩,rfl,rfl,rfl⟩
    · unfold t
      exact le_of_eq (by field_simp)
    · apply (div_le_iff₀ (pow_pos h 5)).mp
      rw [one_div,← inv_pow]
      exact Nat.le_ceil _
    · exact (mul_comm C (δ m)).le.trans_lt ((lt_div_iff₀ hC).mp h₁)
    · have hh : (δ m)^2 ≤ δ m := by rw [sq]; exact mul_le_of_le_one_right h.le hle.le
      exact (mul_le_mul_of_nonneg_left hh hB.le).trans
        ((mul_comm B (δ m)).le.trans_lt ((lt_div_iff₀ hB).mp h₂)).le
  choose d h₁ h₂ h₃ using hex
  have hi : RealTowerBound (fun m => (η m/R/B)⁻¹) := by
    apply ((hu.mul (.const R) (fun _ => hR.le)).mul (.const B) (fun _ => hB.le)).mono
    intro i
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    exact le_of_eq (by ring)
  have hc : RealTowerBound (fun m => (δ m)⁻¹) :=
    ((RealTowerBound.const (1:ℝ)⁻¹).inv_min
      ((RealTowerBound.const (E/C)⁻¹).inv_min hi)).inv_half
  refine ⟨d,⟨?_,?_,?_⟩⟩
  · simp only [h₁]
    exact RealTowerBound.const _
  · simpa only [h₂] using hc
  · simpa only [h₃] using (hc.pow (fun i => (inv_pos.mpr (hd i)).le) 5).ceil

end SarnakK.Hecke
