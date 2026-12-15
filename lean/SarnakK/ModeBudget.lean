module

public import SarnakK.SmoothClass

/-!
# Summing the errors of the angular modes

Only an upper bound on the size of each frequency shell is needed.
The logarithmic conductor cost is separated from the shell radius.
Two powers pay for the radius, and the remaining summation is bounded
by telescoping on finite ranges. No enumeration of the modes is used.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke

private theorem reciprocal_square {x : ℝ} (hx : 1 ≤ x) :
    1 / x ^ 2 ≤ 2 * (1 / x - 1 / (x + 1)) := by
  have hx' : 0 < x := by linarith
  have hy : 0 < x + 1 := by linarith
  field_simp <;> nlinarith

private theorem shell_squares (N : ℕ) :
    (∑ k ∈ Finset.range N, 1 / (1 + (k : ℝ)) ^ 2) ≤ 2 := by
  let u (k : ℕ) := 1 / (1 + (k : ℝ))
  calc
    _ ≤ ∑ k ∈ Finset.range N, 2 * (u k - u (k + 1)) := by
      refine Finset.sum_le_sum ?_
      intro k _
      simp only [u, Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact reciprocal_square (le_add_of_nonneg_right (Nat.cast_nonneg _))
    _ = 2 * (u 0 - u N) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ 2 := by
      have h : 0 ≤ u N := by unfold u; positivity
      rw [show u 0 = 1 by simp [u]]
      linarith

theorem sum_by_shells {I : Type*} (n : I → ℕ) (d : ℕ) (e : I → ℝ)
    {C₀ Z : ℝ} (hC₀ : 0 ≤ C₀) (hZ : 0 ≤ Z)
    (hfin : ∀ k, Set.Finite {i | n i = k})
    (hcard : ∀ k, (Set.ncard {i | n i = k} : ℝ) ≤ C₀ * (1 + (k : ℝ)) ^ d)
    (he : ∀ i, 0 ≤ e i)
    (hle : ∀ i, e i ≤ Z / (1 + (n i : ℝ)) ^ (d + 2)) :
    Summable e ∧ (∑' i, e i) ≤ 2 * C₀ * Z := by
  have hb (S : Finset I) : (∑ i ∈ S, e i) ≤ 2 * C₀ * Z := by
    let N := S.sup n + 1
    have hr : ∀ i ∈ S, n i ∈ Finset.range N := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := n) hi))
    rw [← Finset.sum_fiberwise_of_maps_to hr e]
    calc
      _ ≤ ∑ k ∈ Finset.range N, C₀ * Z * (1 / (1 + (k : ℝ)) ^ 2) := by
        refine Finset.sum_le_sum ?_
        intro k _
        let F := S.filter (fun i => n i = k)
        have hsub : (F : Set I) ⊆ {i | n i = k} := fun i hi => (Finset.mem_filter.mp hi).2
        have hc := Set.ncard_le_ncard hsub (hfin k)
        rw [Set.ncard_coe_finset] at hc
        have hF : (F.card : ℝ) ≤ C₀ * (1 + (k : ℝ)) ^ d :=
          (Nat.cast_le.mpr hc).trans (hcard k)
        calc
          _ ≤ ∑ _i ∈ F, Z / (1 + (k : ℝ)) ^ (d + 2) := by
            refine Finset.sum_le_sum ?_
            intro i hi
            have h := hle i
            rw [(Finset.mem_filter.mp hi).2] at h
            exact h
          _ = (F.card : ℝ) * (Z / (1 + (k : ℝ)) ^ (d + 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ C₀ * (1 + (k : ℝ)) ^ d * (Z / (1 + (k : ℝ)) ^ (d + 2)) :=
            mul_le_mul_of_nonneg_right hF (by positivity)
          _ = _ := by
            rw [pow_add]
            have hx : 0 < 1 + (k : ℝ) := by positivity
            field_simp <;> ring
      _ = C₀ * Z * (∑ k ∈ Finset.range N, 1 / (1 + (k : ℝ)) ^ 2) := by
        rw [Finset.mul_sum]
      _ ≤ C₀ * Z * 2 := mul_le_mul_of_nonneg_left (shell_squares N) (mul_nonneg hC₀ hZ)
      _ = _ := by ring
  exact ⟨summable_of_sum_le he hb, Real.tsum_le_of_sum_le he hb⟩

private theorem mode_shift {B T T₀ C U x : ℝ} (hB : 1 ≤ B) (hT : 1 ≤ T)
    (hT₀ : 1 ≤ T₀) (hC : 0 ≤ C) (hU : 0 ≤ U) (hx : 1 ≤ x) (ht : T ≤ T₀ * x) :
    shiftCost B T (180000 * (C + U + 1)) + 10 ≤
      ((180000 * (C + U + 1) * 7 + 10) * (1 + Real.log (B * T₀) ^ 2)) * x ^ 2 := by
  have hp : 1 ≤ B * T := one_le_mul_of_one_le_of_one_le hB hT
  have hp₀ : 1 ≤ B * T₀ := one_le_mul_of_one_le_of_one_le hB hT₀
  have hlog : Real.log (B * T) ≤ Real.log (B * T₀) + x := by
    have hm : B * T ≤ B * T₀ * x := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ht (by linarith)
    have hl := Real.log_le_log (zero_lt_one.trans_le hp) hm
    rw [Real.log_mul (zero_lt_one.trans_le hp₀).ne' (zero_lt_one.trans_le hx).ne'] at hl
    exact hl.trans (add_le_add le_rfl (Real.log_le_self (by linarith)))
  have hs : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have hu := le_mul_of_one_le_right (sq_nonneg (Real.log (B * T₀))) hs
  have hq : 3 + 2 * Real.log (B * T) ^ 2 ≤ 7 * ((1 + Real.log (B * T₀) ^ 2) * x ^ 2) := by
    linarith only [hs, hu, sq_nonneg (Real.log (B * T₀)), sq_nonneg (Real.log (B * T₀) - x),
      pow_le_pow_left₀ (Real.log_nonneg hp) hlog 2]
  have hw : 1 ≤ (1 + Real.log (B * T₀) ^ 2) * x ^ 2 :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (sq_nonneg _)) hs
  unfold shiftCost
  linarith only [hw, mul_le_mul_of_nonneg_left hq
    (show 0 ≤ 180000 * (C + U + 1) by positivity)]

def modeBudget (A U θ B T₀ C X R L C₀ : ℝ) : ℝ :=
  2 * C₀ * (L * ((180000 * (C + U + 1) * 7 + 10) * (1 + Real.log (B * T₀) ^ 2)) *
    X ^ sigma₀ / 2 + A * (L * (R * X) ^ θ))

theorem mode_budget {I : Type*} (n : I → ℕ) (d : ℕ) (f : I → ℝ → ℂ) (T M : I → ℝ)
    {A U θ B T₀ C X R L C₀ : ℝ} (hA : 0 ≤ A) (hU : 0 ≤ U) (hB : 1 ≤ B)
    (hT₀ : 1 ≤ T₀) (hC : 0 ≤ C) (hX : 1 ≤ X) (hR : 0 < R) (hL : 0 ≤ L) (hC₀ : 0 ≤ C₀)
    (hfin : ∀ k, Set.Finite {i | n i = k})
    (hcard : ∀ k, (Set.ncard {i | n i = k} : ℝ) ≤ C₀ * (1 + (k : ℝ)) ^ d)
    (hT : ∀ i, 1 ≤ T i) (ht : ∀ i, T i ≤ T₀ * (1 + (n i : ℝ)))
    (hM : ∀ i, 0 ≤ M i) (hm : ∀ i, M i ≤ L / (1 + (n i : ℝ)) ^ (d + 5))
    (hf : ∀ i, mellinCost (f i) ≤ L / (1 + (n i : ℝ)) ^ (d + 5)) :
    Summable (fun i => classError A U θ B (T i) C X (M i) R (f i)) ∧
      (∑' i, classError A U θ B (T i) C X (M i) R (f i)) ≤
        modeBudget A U θ B T₀ C X R L C₀ := by
  let W := (180000 * (C + U + 1) * 7 + 10) * (1 + Real.log (B * T₀) ^ 2)
  have hW : 0 ≤ W := by unfold W; positivity
  have hX' : 0 < X := zero_lt_one.trans_le hX
  refine sum_by_shells n d _ (Z := L * W * X ^ sigma₀ / 2 + A * (L * (R * X) ^ θ))
    hC₀ (by positivity) hfin hcard ?_ ?_
  · intro i
    have h₁ := mellinCost_nonneg (f i)
    have h₂ := hM i
    unfold classError shiftCost
    positivity
  intro i
  let x := 1 + (n i : ℝ)
  have hx : 1 ≤ x := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hdec (j : ℕ) (hj : j ≤ 5) : L / x ^ (d + 5) ≤ L / x ^ (d + j) :=
    div_le_div_of_nonneg_left hL (by positivity) (pow_le_pow_right₀ hx (by omega))
  have hc : mellinCost (f i) * (shiftCost B (T i) (180000 * (C + U + 1)) + 10) ≤
      L * W / x ^ (d + 2) := by
    calc
      _ ≤ mellinCost (f i) * (W * x ^ 2) := mul_le_mul_of_nonneg_left
        (mode_shift hB (hT i) hT₀ hC hU hx (ht i)) (mellinCost_nonneg _)
      _ ≤ L / x ^ (d + 4) * (W * x ^ 2) :=
        mul_le_mul_of_nonneg_right ((hf i).trans (hdec 4 (by decide))) (by positivity)
      _ = _ := by
        rw [show d + 4 = d + 2 + 2 from rfl, pow_add x (d + 2) 2]
        field_simp <;> ring
  unfold classError
  calc
    _ ≤ (L * W / x ^ (d + 2)) * X ^ sigma₀ / 2 + A * ((L / x ^ (d + 2)) * (R * X) ^ θ) :=
      add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
        (by norm_num)) (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((hm i).trans (hdec 2 (by decide))) (by positivity)) hA)
    _ = _ := by unfold x; ring

end SarnakK.Hecke
