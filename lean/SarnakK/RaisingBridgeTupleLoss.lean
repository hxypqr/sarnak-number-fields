module

public import SarnakK.RaisingBridgeTupleHaar

/-!
# The first mixed moment and clipping error

For a fixed tuple every label outside its image still has its usual
hit probability. At most J labels are forced. Averaging over tuples
does not introduce a factor depending on their number.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

namespace Ordered

variable {P : Finset (𝓞 K)} {J : ℕ}

variable [∀ p : ↥P, Fintype (𝓞 K ⧸ (principalRow P p)^J)]

theorem depth_eq (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (x : 𝓞 K) :
    depth P x = ∑ p : ↥P, hit (principalRow P p) x / OrdinaryLaw.mass p.val := by
  unfold depth
  rw [← Finset.sum_attach]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := OrdinaryLaw.mass_pos (prime_sign (hp _ p.property)).1
  unfold hit principalRow
  rw [Ideal.mem_span_singleton]
  split
  · exact (div_self h.ne').symm
  simp

theorem tuple_mixed (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hi : Coprime P)
    (hJ : 0 < J) (a : Fin J → ↥P) (v : 𝓞 K) :
    (𝔼 z : Profile P J, depth P (representative hi z+v) *
      hit (tupleIdeal a) (representative hi z+v)) ≤ J + realMass P := by
  let R := Finset.univ.image a
  have hsum : ∑ p : ↥P, (1:ℝ)/OrdinaryLaw.mass p.val = realMass P := by
    unfold realMass
    rw [← Finset.sum_attach P]
    simp only [OrdinaryLaw.mass,normN,Complex.norm_natCast]
    rfl
  have hcount : (∑ p : ↥P, if p ∈ R then (1:ℝ) else 0) ≤ J := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    apply Nat.cast_le.mpr
    simpa [R] using (Finset.card_image_le (s := Finset.univ) (f := a))
  simp only [depth_eq hp,Finset.sum_mul,div_mul_eq_mul_div]
  rw [Finset.expect_sum_comm]
  refine le_trans ?_ (add_le_add hcount hsum.le)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← Finset.expect_div,hit_moment hi v (period_prime p hJ) (period_le hi a)]
  have hpos := OrdinaryLaw.mass_pos (prime_sign (hp _ p.property)).1
  by_cases h : p ∈ R
  · rw [ite_eq_left h]
    refine le_trans ?_ (le_add_of_nonneg_right (one_div_pos.mpr hpos).le)
    rw [div_le_one hpos]
    have hh : 0 < Ideal.absNorm (principalRow P p) := Nat.cast_pos.mp hpos
    exact Nat.cast_le.mpr (Nat.le_of_dvd hh (Ideal.absNorm_dvd_absNorm_of_le le_sup_left))
  have hcop : IsCoprime (principalRow P p) (tupleIdeal a) := by
    refine IsCoprime.prod_right fun j _ => hi ?_
    intro he
    exact h (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he.symm⟩)
  rw [Ideal.isCoprime_iff_sup_eq.mp hcop,Ideal.absNorm_top,Nat.cast_one,ite_eq_right h,zero_add]

theorem depth_mixed (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hn : P.Nonempty)
    (hi : Coprime P) (hJ : 0 < J) (v : 𝓞 K) :
    (𝔼 z : Profile P J, depth P (representative hi z+v) *
      ‖orderedMass P J (representative hi z+v)‖) ≤ J + realMass P := by
  simp only [expansion hp,Finset.mul_sum,mul_left_comm (depth P _) (coeff _)]
  rw [Finset.expect_sum_comm]
  calc
    _ ≤ ∑ a : Fin J → ↥P, coeff a * (J + realMass P) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (tuple_mixed hp hi hJ a v) (coeff_nonneg a)
    _ = _ := by rw [← Finset.sum_mul,coeff_sum hn hp,one_mul]

theorem loss_mean (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hn : P.Nonempty)
    (hi : Coprime P) (hJ : 0 < J) {R W : ℝ}
    (hr : 0 < R) (hw : (R/realMass P)^J ≤ W) (v : 𝓞 K) :
    (𝔼 z : Profile P J, |‖orderedMass P J (representative hi z+v)‖ -
      clipped P J W (representative hi z+v)|) ≤ (J + realMass P) / R := by
  refine (Finset.expect_le_expect fun z _ => clip_loss hp hn hr hw _).trans ?_
  rw [← Finset.expect_div]
  exact div_le_div_of_nonneg_right (depth_mixed hp hn hi hJ v) hr.le

end Ordered
end SarnakK.PrimeTransfer
