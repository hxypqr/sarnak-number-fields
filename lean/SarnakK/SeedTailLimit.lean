module

public import SarnakK.SeedTailControl

/-!
# Uniform smallness of the two exceptional masses
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

open Topology

variable {K : Type} [Field K] [NumberField K] {α : ℝ}

theorem dyadic_order_tendsto :
    Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

theorem lower_upper_small (a : 𝓞 K) (R : ℕ) (hα : 0 < α) {γ ε : ℝ}
    (hg : 0 < γ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Prepared a n α γ)
        (h : Suitable n R (deviation R α n) α),
      (P.cut hg h).lowerError ≤ ε ∧ (P.cut hg h).upperError ≤ ε ∧
      (P.D.m:ℝ)⁻¹ ≤ ε := by
  have hd : Tendsto (fun n => (deviation R α n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (deviation_tendsto R hα)
  have hm : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht : Tendsto (fun n => ((R:ℝ)+5) / deviation R α n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  have h₁ : Tendsto (fun n : ℕ => (invNorm a * γ)⁻¹ * (3/(2:ℝ)^n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (show Tendsto (fun n : ℕ => 3/(2:ℝ)^n) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop hm).const_mul ((invNorm a * γ)⁻¹)
  have h₂ : Tendsto (fun n : ℕ => (γ+2)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht₁ := ht.add h₁
  have ht₂ := ht.add h₂
  rw [add_zero] at ht₁ ht₂
  filter_upwards [ht₁.eventually (gt_mem_nhds hε),ht₂.eventually (gt_mem_nhds hε),
    hm.inv_tendsto_atTop.eventually (gt_mem_nhds hε)] with n hl hu hi
  intro P h
  refine ⟨(P.lower_cost hg h).trans ?_,(P.upper_cost hg h).trans hu.le,?_⟩
  · rw [P.order,Nat.cast_pow,Nat.cast_ofNat]
    exact hl.le
  · rw [P.order,Nat.cast_pow,Nat.cast_ofNat]
    exact hi.le

end SarnakK.Seed
