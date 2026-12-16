module

public import SarnakK.SignBridgeConcatRaw

/-!
# Approximate concatenation of principal lattice slices

The constant is independent of the ball, the selected subset and the
lengths. There is no growth restriction on the norm of a prime other
than the common geometric scale and its square fitting into the box.
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

theorem combine_losses {L J Y x y z t : ℝ} (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (hY : 0 ≤ Y) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : t ≤ Y*y) :
    L * (x + J * (t + z)) ≤ L * (1 + J*(Y+1)) * (x + y + z) := by
  have h₁ : t + z ≤ (Y+1)*(x+y+z) := by
    rw [add_mul,one_mul]
    exact add_le_add (ht.trans (mul_le_mul_of_nonneg_left (by linarith) hY)) (by linarith)
  rw [mul_assoc,add_mul 1,one_mul,mul_assoc J]
  exact mul_le_mul_of_nonneg_left (add_le_add (by linarith) (mul_le_mul_of_nonneg_left h₁ hJ)) hL

set_option maxHeartbeats 900000 in
theorem slice_concat (e : Coordinates K) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (A : BallSupply K) (P N : ℕ), M * (P:ℝ)^2 ≤ N →
      ∀ (T : Finset (𝓞 K)), T ⊆ A.T P → T.Nonempty →
        ∀ [∀ p : ↥T, Fintype (LatticeClass p.val)], ∀ f : 𝓞 K → ℂ,
          (∀ x ∈ cube e N, ‖f x‖ ≤ 1) →
          (𝔼 p : ↥T, sliceAverage (cube e N) p.val (n+1) f)^(2^cost (n+1)) ≤
            M * (complexBoxUniformity (cube e N) (rank (n+1)) f ^ (2^rank (n+1) : ℕ) +
              (P:ℝ)^2 / N + 1 / T.card) := by
  obtain ⟨B,hB,hsec⟩ := sections e
  obtain ⟨C,hC,hsc⟩ := sliceAverage_scale_uniform e n
  let L := (normalization dK (n+1) C)^(2^cost (n+1))
  let Y := 2*slope dK * B^2
  let J := loss (n+1)
  let M := max (max (4*B^2) C) (L * (1 + J*(Y+1)))
  have hM : 0 < M := hC.trans_le ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨M,hM,?_⟩
  intro A P N hN T h ht inst f hf
  obtain ⟨p,hp⟩ := ht
  have hP := ((A.full P _).mp (h hp)).1
  have hP' : 1 ≤ (P:ℝ) := by exact_mod_cast hP
  have hN' : 0 < N := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) hN)
  have := modRing_finite K (show 0 < 4*N by omega)
  let _ := Fintype.ofFinite (ModRing K (4*N))
  have hs : C*P ≤ (N:ℝ) := (mul_le_mul
    ((le_max_right _ _).trans (le_max_left _ _)) (le_self_pow₀ hP' (by decide : (2:ℕ) ≠ 0))
    (by positivity) hM.le).trans hN
  have hr : (radius B P : ℝ) ≤ B^2 * (P:ℝ)^2 := by
    rw [← mul_pow]; exact Nat.floor_le (sq_nonneg _)
  have hD : 4*radius B P ≤ N := by
    have ht' : 4*(radius B P:ℝ) ≤ (N:ℝ) := by
      refine (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 4)).trans ?_
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)).trans hN
    exact_mod_cast ht'
  obtain ⟨ha,hb⟩ := hsec A P T h
  refine (concat_raw n A h ⟨p,hp⟩ hN' hD ha hb hC f hf
    (fun q => hsc A P N hs _ (h q.property) f)).trans ?_
  have hL : 0 ≤ L := pow_nonneg (normalization_pos _ _ hC).le _
  have hY : 0 ≤ Y := by unfold Y slope; positivity
  have hx : 0 ≤ complexBoxUniformity (cube e N) (rank (n+1)) f ^ (2^rank (n+1) : ℕ) := by
    rw [rank_succ,← add_assoc,pow_succ (2:ℕ),pow_mul]
    exact sq_nonneg _
  have h₁ : 2 * (slope dK * ((radius B P:ℝ) / N)) ≤ Y * ((P:ℝ)^2 / N) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hr (Nat.cast_nonneg N)) (by unfold slope; positivity))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    unfold Y
    ring
  exact (combine_losses hL (loss_nonneg _) hY hx (by positivity) (by positivity) h₁).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end SarnakK.DifferenceLaw
