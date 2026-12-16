module

public import SarnakK.RaisingBridgeMultiple

/-!
# Divisibility of triangular multiplication corrections

All nonmixed terms cancel in the four-term difference. Every
remaining term has at least two factors from the input coordinates.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.IntegerMultiple
open Malcev MvPolynomial
open scoped Classical

variable {ι : Type} {m b n : ℕ}

theorem mixed (p : MvPolynomial (ι ⊕ ι) ℚ) (hb : ∀ a ∈ p.support, (p.coeff a).den ∣ b)
    (hle : b*n ∣ m^2) {x y : ι → ℝ}
    (hx : ∀ i, IntegerMultiple m (x i)) (hy : ∀ i, IntegerMultiple m (y i)) :
    let f (u v : ι → ℝ) := p.eval₂ (algebraMap ℚ ℝ) (Sum.elim u v)
    IntegerMultiple n (f x y - f x 0 - (f 0 y - f 0 0)) := by
  intro f
  unfold f
  simp only [eval₂_eq,← Finset.sum_sub_distrib]
  apply sum
  intro a ha
  by_cases hl : ∃ i, Sum.inl i ∈ a.support
  · by_cases hr : ∃ i, Sum.inr i ∈ a.support
    · obtain ⟨i,hi⟩ := hl
      obtain ⟨j,hj⟩ := hr
      have hd : 2 ≤ ∑ k ∈ a.support, a k := by
        rw [← Finset.add_sum_erase _ _ hi]
        have h₁ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have h₂ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
        have hh := Finset.single_le_sum (f := fun k => a k) (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr (show Sum.inr j ≠ Sum.inl i ∧ Sum.inr j ∈ a.support from
            ⟨by simp,hj⟩))
        omega
      have hz (u : ι → ℝ) :
          (∏ k ∈ a.support, (Sum.elim (0 : ι → ℝ) u k) ^ a k) = 0 := by
        apply Finset.prod_eq_zero hi
        rw [Sum.elim_inl,Pi.zero_apply,zero_pow (Finsupp.mem_support_iff.mp hi)]
      have hz' :
          (∏ k ∈ a.support, (Sum.elim x (0 : ι → ℝ) k) ^ a k) = 0 := by
        apply Finset.prod_eq_zero hj
        rw [Sum.elim_inr,Pi.zero_apply,zero_pow (Finsupp.mem_support_iff.mp hj)]
      rw [hz',hz,hz,mul_zero,sub_zero,sub_zero,sub_zero]
      apply rational (hb a ha)
      refine (prod (m := m) (f := Sum.elim x y) (k := fun k => a k) a.support ?_).weaken
        (hle.trans (pow_dvd_pow _ hd))
      rintro (k|k) _
      · exact hx k
      exact hy k
    have he (u : ι → ℝ) : (∏ k ∈ a.support, Sum.elim u y k ^ a k) =
        ∏ k ∈ a.support, Sum.elim u (0 : ι → ℝ) k ^ a k := by
      apply Finset.prod_congr rfl
      rintro (k|k) hk
      · rfl
      exact (hr ⟨k,hk⟩).elim
    rw [he x,he 0,sub_self,sub_self,sub_self]
    exact zero _
  have he (u : ι → ℝ) : (∏ k ∈ a.support, Sum.elim x u k ^ a k) =
      ∏ k ∈ a.support, Sum.elim (0 : ι → ℝ) u k ^ a k := by
    apply Finset.prod_congr rfl
    rintro (k|k) hk
    · exact (hl ⟨k,hk⟩).elim
    rfl
  rw [he y,he 0,sub_self]
  exact zero _

theorem correction {p : Presentation} {M : Realization p} {s D : ℕ}
    (h : NilSize M s D)
    (hb : ∀ i, ∀ a ∈ (M.law.mulPoly i).support, ((M.law.mulPoly i).coeff a).den ∣ b)
    (hle : b*n ∣ m^2) {x y : M.G}
    (hx : ∀ i, IntegerMultiple m (M.law.coord x i))
    (hy : ∀ i, IntegerMultiple m (M.law.coord y i)) (i) :
    IntegerMultiple n (M.law.coord (x*y) i - M.law.coord x i - M.law.coord y i) := by
  have hh := mixed (M.law.mulPoly i) (hb i) hle hx hy
  dsimp only at hh
  rw [← h.identity,← M.law.mulLaw,← M.law.mulLaw,← M.law.mulLaw,← M.law.mulLaw,
    one_mul,mul_one,one_mul,h.identity,Pi.zero_apply,sub_zero] at hh
  exact hh

end SarnakK.PrimeTransfer.IntegerMultiple
