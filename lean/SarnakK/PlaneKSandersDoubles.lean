module

public import SarnakK.RealizeKBohrAdd

/-!
# Replacing a small Bohr radius by iterated doubles
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
open Real

variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ} {r t : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G] {A T : Finset G}

theorem double_gain {z : ℂ} (hz : ‖z-1‖ ≤ 1/4) :
    (3/2:ℝ) * ‖z-1‖ ≤ ‖z*z-1‖ := by
  have h := norm_sub_le (z+1) (z-1)
  rw [show z+1-(z-1) = 2 by ring,Complex.norm_ofNat] at h
  rw [show z*z-1 = (z+1)*(z-1) by ring,norm_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

omit [Fintype G] in
theorem double_tests (S : Finset (AddChar G ℂ)) (n : ℕ) :
    ∃ T : Finset (AddChar G ℂ), T.card ≤ (n+1)*S.card ∧
      ∀ x ∈ bohr T (1/4), ∀ χ ∈ S, (3/2:ℝ)^n * ‖χ x-1‖ ≤ 1/4 := by
  induction n generalizing S with
  | zero => exact ⟨S,by simp,fun x hx χ hχ => by simpa using hx χ hχ⟩
  | succ n ih =>
    obtain ⟨T,hT,ht⟩ := ih (S.image fun χ => χ+χ)
    refine ⟨S ∪ T,?_,fun x hx χ hχ => ?_⟩
    · refine (Finset.card_union_le ..).trans ?_
      rw [Nat.succ_mul,add_comm _ S.card]
      exact Nat.add_le_add_left (hT.trans (Nat.mul_le_mul_left _ Finset.card_image_le)) _
    have hx' : x ∈ bohr T (1/4) := fun _ h => hx _ (Finset.mem_union_right _ h)
    have hh := ht x hx' (χ+χ) (Finset.mem_image.mpr ⟨χ,hχ,rfl⟩)
    rw [AddChar.add_apply] at hh
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (double_gain (hx χ (Finset.mem_union_left _ hχ))) (by positivity)).trans hh

theorem double_power (k : ℕ) :
    2^(k+32)*(k:ℝ)^4 ≤ (3/2:ℝ)^(2*(5*k+32)) := by
  have hk : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  calc
    _ ≤ (2:ℝ)^(k+32)*(2^k)^4 := by gcongr
    _ = (2:ℝ)^(5*k+32) := by rw [← pow_mul,← pow_add]; congr 1; omega
    _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

omit [Fintype G] in
theorem fixed_tests (S : Finset (AddChar G ℂ)) (hk : 1 ≤ k)
    (hs : S.card ≤ 2^28*k^4) :
    ∃ T : Finset (AddChar G ℂ), T.card ≤ 2^40*k^5 ∧
      bohr T (1/4) ⊆ bohr S ((2^(k+32)*(k:ℝ)^4)⁻¹) := by
  obtain ⟨T,hT,ht⟩ := double_tests S (2*(5*k+32))
  refine ⟨T,hT.trans ?_,fun x hx χ hχ => ?_⟩
  · have hh : 2*(5*k+32)+1 ≤ 75*k := by omega
    exact (Nat.mul_le_mul hh hs).trans (by nlinarith [show 0 ≤ k^5 by positivity])
  rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
  exact ((mul_le_mul_of_nonneg_right (double_power k) (norm_nonneg _)).trans
    (ht x hx χ hχ)).trans (by norm_num)

end SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
