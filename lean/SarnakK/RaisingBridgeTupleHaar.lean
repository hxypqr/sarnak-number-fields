module

public import SarnakK.RaisingBridgeTupleDepth

/-!
# The exact mean in the primary CRT space

Arbitrary translations preserve the uniform measure. In particular
the density has mean one at each site of a box, even for repeated
labels.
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

def representative (hi : Coprime P) (z : Profile P J) : 𝓞 K :=
  Quotient.out ((profileEquiv hi J).symm z)

omit [NumberField K] in
theorem representative_mk (hi : Coprime P) (z : Profile P J) :
    Ideal.Quotient.mk (period P J) (representative hi z) = (profileEquiv hi J).symm z :=
  Ideal.Quotient.mk_out _

omit [NumberField K] in
theorem profile_rep (hi : Coprime P) (z : Profile P J) :
    profile P J (representative hi z) = z := by
  rw [← profileEquiv_mk hi,representative_mk,Equiv.apply_symm_apply]

theorem rep_density (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hi : Coprime P)
    (J : ℕ) (x v : 𝓞 K) :
    ‖orderedMass P J (representative hi (profile P J x)+v)‖ = ‖orderedMass P J (x+v)‖ := by
  apply period_invariance hp hi
  rw [add_sub_add_right_eq_sub,← Ideal.Quotient.eq,representative_mk,
    ← profileEquiv_mk hi,Equiv.symm_apply_apply]

variable [∀ p : ↥P, Fintype (𝓞 K ⧸ (principalRow P p)^J)]

theorem hit_mean (hi : Coprime P) (v : 𝓞 K) {I : Ideal (𝓞 K)}
    (hI : period P J ≤ I) :
    (𝔼 z : Profile P J, hit I (representative hi z+v)) = 1 := by
  let _ := Fintype.ofEquiv (Profile P J) (profileEquiv hi J).symm
  refine Eq.trans ?_ (idealMark_mean hI)
  let f := (profileEquiv hi J).symm.trans (Equiv.addRight (Ideal.Quotient.mk (period P J) v))
  refine Fintype.expect_equiv f _ _ fun z => ?_
  change _ = idealMark hI ((profileEquiv hi J).symm z + Ideal.Quotient.mk (period P J) v)
  rw [← representative_mk,← map_add,idealMark_mk]
  rfl

theorem hit_moment (hi : Coprime P) (v : 𝓞 K) {I R : Ideal (𝓞 K)}
    (hI : period P J ≤ I) (hR : period P J ≤ R) :
    (𝔼 z : Profile P J, hit I (representative hi z+v) * hit R (representative hi z+v)) =
      (Ideal.absNorm (I ⊔ R) : ℝ) := by
  let _ := Fintype.ofEquiv (Profile P J) (profileEquiv hi J).symm
  refine Eq.trans ?_ (idealMark_moment hI hR)
  let f := (profileEquiv hi J).symm.trans (Equiv.addRight (Ideal.Quotient.mk (period P J) v))
  refine Fintype.expect_equiv f _ _ fun z => ?_
  change _ = idealMark hI ((profileEquiv hi J).symm z + Ideal.Quotient.mk (period P J) v) *
    idealMark hR ((profileEquiv hi J).symm z + Ideal.Quotient.mk (period P J) v)
  rw [← representative_mk,← map_add,idealMark_mk,idealMark_mk]
  rfl

theorem mass_mean (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hn : P.Nonempty)
    (hi : Coprime P) (v : 𝓞 K) :
    (𝔼 z : Profile P J, ‖orderedMass P J (representative hi z+v)‖) = 1 := by
  simp only [expansion hp]
  rw [Finset.expect_sum_comm]
  simp only [← Finset.mul_expect,hit_mean hi v (period_le hi _),mul_one,coeff_sum hn hp]

end Ordered
end SarnakK.PrimeTransfer
