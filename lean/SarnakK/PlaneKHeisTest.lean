module

public import SarnakK.PlaneKHeisLipschitz

/-!
# Bounded tests on the Heisenberg quotient
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Heisenberg
open Malcev PrimeTransfer MvPolynomial
open scoped Classical BigOperators

variable {r D : ℕ}

variable {Q : Fin r → Fin r → ℝ} {χ : Space r → ℂ} {K : ℝ}
    (hs : ∀ v, 1/4 < ‖v‖ → χ v = 0)

include hs

theorem shared_lift (Q : Fin r → Fin r → ℝ) (a b : H r)
    (hd : ‖a.x-b.x‖ ≤ 1/4) (h : wave Q χ a ≠ wave Q χ b) :
    ∃ k : Fin r → ℤ, ‖a.x+embed k‖ ≤ 1/2 ∧ ‖b.x+embed k‖ ≤ 1/2 := by
  by_cases ha : wave Q χ a = 0
  · have hb : wave Q χ b ≠ 0 := fun he => h (ha.trans he.symm)
    obtain ⟨k,hk⟩ := active_lift Q hs hb
    refine ⟨k,?_,by linarith⟩
    have he : a.x+embed k = a.x-b.x+(b.x+embed k) := by abel
    rw [he]
    exact (norm_add_le ..).trans (by linarith)
  obtain ⟨k,hk⟩ := active_lift Q hs ha
  refine ⟨k,by linarith,?_⟩
  have he : b.x+embed k = b.x-a.x+(a.x+embed k) := by abel
  rw [he]
  rw [norm_sub_rev] at hd
  exact (norm_add_le ..).trans (by linarith)

theorem wave_lip (hQ : ∀ i j, |Q i j| ≤ 1) (hk : 0 ≤ K)
    (hχ : ∀ v, ‖χ v‖ ≤ 1) (hl : ∀ v w, ‖χ v-χ w‖ ≤ K*‖v-w‖) (a b : H r) :
    ‖wave Q χ a - wave Q χ b‖ ≤ (K+100*((r:ℝ)+1)^2)*‖coord r (a*b⁻¹)‖ := by
  by_cases h : wave Q χ a = wave Q χ b
  · rw [h,sub_self,norm_zero]
    positivity
  rcases le_or_gt ‖a.x-b.x‖ (1/4) with hd|hd
  · obtain ⟨k,ha,hb⟩ := shared_lift hs Q a b hd h
    rw [wave_at Q hs a ha,wave_at Q hs b hb]
    exact patch_lip hQ hk hχ hl a b k (by linarith) (by linarith)
  have hd' := hd.trans_le (displacement a b).1
  have hs' : 8 ≤ K+100*((r:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) r]
  refine (norm_sub_le ..).trans ((add_le_add (wave_norm Q hs hχ a) (wave_norm Q hs hχ b)).trans ?_)
  exact le_trans (by norm_num : (1:ℝ)+1 ≤ 8*(1/4))
    (mul_le_mul hs' hd'.le (by norm_num) (by positivity))

omit hs in
theorem table_room (hk : 0 ≤ K) (hd : K+100*((r:ℝ)+1)^2 ≤ D) : r+2 ≤ D := by
  have hh : (r:ℝ)+2 ≤ D := by nlinarith [Nat.cast_nonneg (α:=ℝ) r]
  exact_mod_cast hh

theorem wave_test (hQ : ∀ i j, |Q i j| ≤ 1) (hk : 0 ≤ K)
    (hχ : ∀ v, ‖χ v‖ ≤ 1) (hl : ∀ v w, ‖χ v-χ w‖ ≤ K*‖v-w‖)
    (hd : K+100*((r:ℝ)+1)^2 ≤ D) : (table (table_room hk hd)).BoundedTest (wave Q χ) := by
  have hd' := table_room hk hd
  refine ⟨fun a => (wave_norm Q hs hχ a).trans (by exact_mod_cast (show 1 ≤ D by omega)),
    wave_periodic Q χ,fun a b => ?_⟩
  exact (wave_lip hs hQ hk hχ hl a b).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

end SarnakK.Hecke.CoordinateInverse.Heisenberg
