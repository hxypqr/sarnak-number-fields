module

public import SarnakK.MixedKKaiTranslate

/-!
# Power-scale room for quantitative lattice tests
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open Hecke IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "IdlK" => Ideal (𝓞 K)

variable {N k : ℕ}

theorem saving_at_most_one (N : ℕ) (hL : 0 ≤ Real.log (N:ℝ)) (v : ℝ) :
    saving N v ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hL v))

theorem saving_growing {v α : ℝ} (hv : v < 1) (hα : 0 < α) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C ≤ saving N v * (N:ℝ)^α := by
  filter_upwards [logN_tendsto.eventually (rpow_gap hv (2/α)),
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop
      (show 0 < α/2 by positivity)).eventually (eventually_ge_atTop C)),
    eventually_gt_atTop 0] with N h hC hn
  rw [Real.rpow_one,div_mul_eq_mul_div,div_le_iff₀ hα] at h
  have hn' := (Nat.cast_pos (α:=ℝ)).mpr hn
  refine hC.trans ?_
  rw [Real.rpow_def_of_pos hn',Real.rpow_def_of_pos hn',saving,level,← Real.exp_add,
    Real.exp_le_exp]
  linarith

theorem saving_const {u v : ℝ} (hu : 0 < u) (huv : u < v) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C * saving N v ≤ saving N u := by
  filter_upwards [saving_once hu huv 1,
    logN_tendsto.eventually (eventually_ge_atTop C)] with N h hC
  rw [pow_one] at h
  exact (mul_le_mul_of_nonneg_right hC (saving_pos N v).le).trans
    (h.trans (by linarith [saving_pos N u]))

theorem slab_large {e : Coordinates K} {R C δ : ℝ} (hR : 1 ≤ R)
    (hC : 0 ≤ C) (hd : 0 < δ) (hr : 2*slabCost e C ≤ δ*R)
    {S : Finset (𝓞 K)} (hs : S ⊆ centredBox e (C*R)) (hc : δ*R^dK < S.card)
    (φ : K →+* ℂ) : ∃ x ∈ S, δ*R < 4*slabCost e C*‖φ (x:K)‖ := by
  have hR' := zero_lt_one.trans_le hR
  have hh := slabCost_pos e hC
  by_contra! hn
  let Z := δ*R/(4*slabCost e C)
  have hz : 0 ≤ Z := by unfold Z; positivity
  have h₀ := slab_packing hR hC hz hs φ (fun x hx =>
    (le_div_iff₀' (by positivity)).mpr (hn x hx))
  have h₁ := (mul_lt_mul_of_pos_right hc hR').trans_le h₀
  have h₂ : δ*R < slabCost e C*(2*Z+1) := by
    apply lt_of_mul_lt_mul_right _ (pow_nonneg hR'.le dK)
    convert h₁ using 1 <;> ring
  have h₃ : 4*slabCost e C*Z = δ*R := by unfold Z; field_simp
  nlinarith

end SarnakK.PrimeClasses.Kai.Vaughan
