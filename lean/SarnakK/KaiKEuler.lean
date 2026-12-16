module

public import SarnakK.KaiKEulerEstimate
public import SarnakK.LatticeMean

/-!
# Absolute convergence of the local product in the simultaneous estimate

The pairwise kernel condition alone controls the tail of the product.
The constants below do not depend on the affine shifts. The exceptional
primes depend on the indices of the kernel images.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {d t p : ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "Maps" => Fin t → (Fin d → ℤ) →ₗ[ℤ] 𝓞 K


theorem GoodPrime.beta_bound {L : Maps} (h : GoodPrime L p)
    (b : Fin t → 𝓞 K) (ht : 2 ≤ t) (hp : p.Prime) (hlarge : 2 * dK ≤ p) :
    |beta b L p - 1| ≤ 2^t * (t:ℝ)^2 * (dK:ℝ)^2 / (p:ℝ)^2 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
  let u := density (ModRing K p)
  have hpos : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hhalf : (dK:ℝ) / p ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hpos (by norm_num),one_mul,mul_comm]
    exact_mod_cast hlarge
  have hu : 0 ≤ u := Finset.expect_nonneg (fun x _ => by unfold bad; split <;> norm_num)
  have hu' : u ≤ (dK:ℝ) / p := density_le hp (cast_zero K p) (card_modRing K p)
  have hv : (1:ℝ)/2 ≤ 1 - u := by linarith
  have hs : 0 < (1-u)^t := pow_pos (by linarith) _
  have hr : (p:ℝ)^dK / (Nat.card (ModRing K p)ˣ:ℝ) = (1-u)⁻¹ := by
    rw [show 1-u = _ from density_via_units (ModRing K p),card_modRing,Nat.cast_pow,inv_div]
  rw [beta_eq,factor,dite_eq_left hp,hr,inv_pow,← div_eq_inv_mul,div_sub_one hs.ne',
    abs_div,abs_of_pos hs]
  refine le_trans ?_ ((div_le_div_of_nonneg_right (h.estimate b ht) hs.le).trans ?_)
  · apply le_of_eq
    congr 3
    refine Finset.expect_congr rfl fun _ _ => ?_
    unfold residueForm
    congr 1
  calc
    _ ≤ (t:ℝ)^2 * ((dK:ℝ) / p)^2 / ((1:ℝ)/2)^t :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hu' 2) (sq_nonneg _))
        (by positivity) (pow_le_pow_left₀ (by norm_num) hv t)
    _ = _ := by rw [div_pow,one_div,inv_pow,div_inv_eq_mul]; ring

variable {L : Fin t → (Fin d → ℤ) →ₗ[ℤ] 𝓞 K} (ht : 2 ≤ t)
  (hL : ∀ j k, j ≠ k →
    Finite (𝓞 K ⧸ LinearMap.range ((L j).domRestrict (LinearMap.ker (L k)))))

include ht hL in
theorem beta_bound_eventually :
    ∀ᶠ p : ℕ in atTop, ∀ b : Fin t → 𝓞 K,
      |beta b L p - 1| ≤ 2^t * (t:ℝ)^2 * (dK:ℝ)^2 / (p:ℝ)^2 := by
  filter_upwards [eventually_good L hL,eventually_ge_atTop (2*dK)] with p h hp b
  by_cases hp' : p.Prime
  · exact (h hp').beta_bound b ht hp' hp
  rw [beta,dite_eq_right hp',sub_self,abs_zero]
  positivity

include ht hL in
theorem summable_beta_sub_one (b : Fin t → 𝓞 K) :
    Summable (fun p : ℕ => beta b L p - 1) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left
    (2^t * (t:ℝ)^2 * (dK:ℝ)^2)
  refine Summable.of_norm_bounded_eventually_nat h ?_
  filter_upwards [beta_bound_eventually ht hL] with p hp
  rw [Real.norm_eq_abs,← mul_div_assoc,mul_one]
  exact hp b

include ht hL in
theorem summable_abs_beta_sub_one (b : Fin t → 𝓞 K) :
    Summable (fun p : ℕ => |beta b L p - 1|) :=
  (summable_beta_sub_one ht hL b).abs

include ht hL in
theorem multipliable_beta (b : Fin t → 𝓞 K) :
    Multipliable (beta b L) := by
  simpa only [add_sub_cancel] using
    Real.multipliable_one_add_of_summable (summable_beta_sub_one ht hL b)

include ht hL in
theorem beta_partial_products (b : Fin t → 𝓞 K) :
    Tendsto (fun N => ∏ p ∈ Finset.range N, beta b L p) atTop (𝓝 (∏' p, beta b L p)) :=
  (multipliable_beta ht hL b).tendsto_prod_tprod_nat

end SarnakK.PrimeClasses.Kai
