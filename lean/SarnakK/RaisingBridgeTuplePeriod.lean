module

public import SarnakK.RaisingBridgeTuples
public import SarnakK.HeckeBridgePeriod

/-!
# A product of prime powers resolves every ordered tuple

Each coordinate uses the full exponent J, including at repeated
labels. When one coordinate changes, only tuples using that label
can contribute to the difference.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

namespace Ordered

variable {P : Finset (𝓞 K)} {J : ℕ}

def period (P : Finset (𝓞 K)) (J : ℕ) : Ideal (𝓞 K) :=
  ⨅ p : ↥P, (principalRow P p)^J

abbrev Profile (P : Finset (𝓞 K)) (J : ℕ) :=
  (p : ↥P) → 𝓞 K ⧸ (principalRow P p)^J

def profile (P : Finset (𝓞 K)) (J : ℕ) (x : 𝓞 K) : Profile P J :=
  fun _p => Ideal.Quotient.mk _ x

def Coprime (P : Finset (𝓞 K)) : Prop :=
  Pairwise (fun p q : ↥P => IsCoprime (principalRow P p) (principalRow P q))

omit [NumberField K] in
theorem power_product (hi : Coprime P) (J : ℕ) (R : Finset ↥P) :
    (∏ p ∈ R, (principalRow P p)^J) = ⨅ p ∈ R, (principalRow P p)^J :=
  Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun _ _ _ _ h => (hi h).pow)

omit [NumberField K] in
theorem period_eq (hi : Coprime P) (J : ℕ) :
    period P J = (∏ p : ↥P, principalRow P p)^J := by
  rw [← Finset.prod_pow,power_product hi]
  simp [period]

def profileEquiv (hi : Coprime P) (J : ℕ) :
    (𝓞 K ⧸ period P J) ≃ Profile P J :=
  (Ideal.quotientInfRingEquivPiQuotient (fun p : ↥P => (principalRow P p)^J)
    (fun _ _ h => (hi h).pow)).toEquiv

omit [NumberField K] in
theorem profileEquiv_mk (hi : Coprime P) (J : ℕ) (x : 𝓞 K) :
    profileEquiv hi J (Ideal.Quotient.mk _ x) = profile P J x := rfl

omit [NumberField K] in
theorem partial_le (a : Fin J → ↥P) (R : Finset ↥P) (ha : ∀ j, a j ∈ R) :
    (∏ p ∈ R, (principalRow P p)^J) ≤ tupleIdeal a := by
  rw [Finset.prod_pow]
  have he : (∏ p ∈ R, principalRow P p)^J =
      ∏ _j : Fin J, ∏ p ∈ R, principalRow P p := by simp
  rw [he]
  exact Finset.prod_le_prod (fun j _ => Ideal.prod_le_inf.trans (Finset.inf_le (ha j)))

omit [NumberField K] in
theorem period_le (hi : Coprime P) (a : Fin J → ↥P) :
    period P J ≤ tupleIdeal a := by
  rw [period_eq hi,← Finset.prod_pow]
  exact partial_le a Finset.univ (fun _ => Finset.mem_univ _)

omit [NumberField K] in
theorem period_prime (p : ↥P) (hJ : 0 < J) : period P J ≤ principalRow P p :=
  (iInf_le _ p).trans (Ideal.pow_le_self hJ.ne')

theorem hit_eq {I : Ideal (𝓞 K)} {x y : 𝓞 K} (h : x-y ∈ I) : hit I x = hit I y := by
  have he : x ∈ I ↔ y ∈ I := by
    constructor
    · intro hx
      simpa only [sub_sub_cancel] using I.sub_mem hx h
    intro hy
    simpa only [sub_add_cancel] using I.add_mem h hy
  simp only [hit,he]

theorem period_invariance (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hi : Coprime P)
    {x y : 𝓞 K} (h : x-y ∈ period P J) :
    ‖orderedMass P J x‖ = ‖orderedMass P J y‖ := by
  rw [expansion hp,expansion hp]
  exact Finset.sum_congr rfl fun a _ => congrArg _ (hit_eq (period_le hi a h))

theorem resample_invariance (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hi : Coprime P)
    (p : ↥P) {x y : 𝓞 K}
    (h : ∀ q : ↥P, q ≠ p → x-y ∈ (principalRow P q)^J)
    (hx : x ∉ principalRow P p) (hy : y ∉ principalRow P p) :
    ‖orderedMass P J x‖ = ‖orderedMass P J y‖ := by
  rw [expansion hp,expansion hp]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : ∃ j, a j = p
  · obtain ⟨j,rfl⟩ := ha
    have ha' : tupleIdeal a ≤ principalRow P (a j) :=
      Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ j))
    simp [hit,show x ∉ tupleIdeal a from fun hh => hx (ha' hh),
      show y ∉ tupleIdeal a from fun hh => hy (ha' hh)]
  push Not at ha
  let R := Finset.univ.erase p
  have hd : x-y ∈ ∏ q ∈ R, (principalRow P q)^J := by
    rw [power_product hi]
    simp only [Ideal.mem_iInf]
    exact fun q hq => h q (Finset.mem_erase.mp hq).1
  have hs : ∀ j, a j ∈ R := fun j => Finset.mem_erase.mpr ⟨ha j,Finset.mem_univ _⟩
  rw [hit_eq (partial_le a R hs hd)]

end Ordered
end SarnakK.PrimeTransfer
