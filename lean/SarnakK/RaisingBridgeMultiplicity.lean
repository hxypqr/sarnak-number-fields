module

public import SarnakK.RaisingBridgeTuples
public import SarnakK.HeckeBridgePeriod

/-!
# The additional multiplicity from inserting one prime

In an ordered tuple the new prime can be assigned to at most J
positions. This estimate also applies when the original integer
already has positive valuation at that prime.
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

variable {p : 𝓞 K}

theorem distinct_hit (hp : Prime (Ideal.span {p})) {q : 𝓞 K}
    (hq : Prime (Ideal.span {q})) (hd : Ideal.span {q} ≠ Ideal.span {p}) (x : 𝓞 K) :
    q ∣ p*x ↔ q ∣ x := by
  have hpr := Ideal.isPrime_of_prime hq
  have hn : p ∉ Ideal.span {q} := by
    intro hh
    exact hd (((Ideal.isPrime_of_prime hp).isMaximal_of_ne_bot hp.ne_zero).eq_of_le
      hpr.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hh)).symm
  exact ⟨fun h => Ideal.mem_span_singleton.mp
    ((hpr.mem_or_mem (Ideal.mem_span_singleton.mpr h)).resolve_left hn),
    fun h => dvd_mul_of_dvd_right h _⟩

theorem increment_step (hp : ∀ q ∈ P, Prime (Ideal.span {q}))
    (hi : Set.InjOn (fun q : 𝓞 K => Ideal.span ({q} : Set (𝓞 K))) ↑P) (h : p ∈ P)
    (J : ℕ) (x : 𝓞 K) :
    ‖orderedMass P (J+1) (p*x)‖ ≤
      (∑ q ∈ P, if q ∣ x then ‖orderedMass P J (p*quotient q x)‖ / realMass P else 0) +
        ‖orderedMass P J x‖ / realMass P := by
  have hm := (realMass_pos (show P.Nonempty from ⟨p,h⟩) hp).le
  have hs : (∑ q ∈ P, if q = p then ‖orderedMass P J x‖ / realMass P else 0) =
      ‖orderedMass P J x‖ / realMass P := by simp [h]
  rw [norm_succ,← hs,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q hq => ?_
  by_cases he : q = p
  · subst q
    rw [ite_eq_left (dvd_mul_right p x),quotient_mul (prime_sign (hp p h)).1,ite_eq_left rfl]
    exact le_add_of_nonneg_left (by split <;> positivity)
  have hd : Ideal.span {q} ≠ Ideal.span {p} := fun e => he (hi hq h e)
  rw [ite_eq_right he,add_zero,distinct_hit (hp p h) (hp q hq) hd]
  by_cases hx : q ∣ x
  · obtain ⟨m,rfl⟩ := hx
    rw [ite_eq_left (dvd_mul_right q m),ite_eq_left (dvd_mul_right q m),mul_left_comm p q m,
      quotient_mul (prime_sign (hp q hq)).1,quotient_mul (prime_sign (hp q hq)).1]
  simp [hx]

theorem increment (hp : ∀ q ∈ P, Prime (Ideal.span {q}))
    (hi : Set.InjOn (fun q : 𝓞 K => Ideal.span ({q} : Set (𝓞 K))) ↑P) (h : p ∈ P)
    (J : ℕ) (x : 𝓞 K) :
    ‖orderedMass P J (p*x)‖ ≤ ‖orderedMass P J x‖ +
      (J:ℝ)/realMass P * ‖orderedMass P (J-1) x‖ := by
  induction J generalizing x with
  | zero => simp [orderedMass]
  | succ J ih =>
    refine (increment_step hp hi h J x).trans ?_
    have hm := (realMass_pos (show P.Nonempty from ⟨p,h⟩) hp).le
    have hs : (∑ q ∈ P, if q ∣ x then ‖orderedMass P J (p*quotient q x)‖ / realMass P else 0)
        ≤ ‖orderedMass P (J+1) x‖ + (J:ℝ)/realMass P * ‖orderedMass P J x‖ := by
      rw [norm_succ]
      rcases J with _|j
      · simp only [orderedMass,Nat.cast_zero,zero_div,zero_mul,add_zero,le_refl]
      rw [norm_succ P j x,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q _ => ?_
      by_cases hd : q ∣ x
      · simp only [ite_eq_left hd]
        refine (div_le_div_of_nonneg_right (ih (quotient q x)) hm).trans_eq ?_
        rw [Nat.add_sub_cancel]
        ring
      simp [hd]
    refine (add_le_add hs le_rfl).trans_eq ?_
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    ring

end Ordered
end SarnakK.PrimeTransfer
