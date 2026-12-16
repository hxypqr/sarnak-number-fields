module

public import SarnakK.PlaneKWBoundary

/-!
# A finite differencing inequality with a prescribed set of shifts
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph.Weyl
open NumberField OrdinaryLaw Filter Horizontal SimLift MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "dK" => Module.finrank ℚ K

variable {X : Type} {S : Finset X}

theorem norm_avg_le (f : X → ℂ) (S : Finset X) :
    ‖𝔼 x ∈ S, f x‖ ≤ 𝔼 x ∈ S, ‖f x‖ := by
  rw [Finset.expect_eq_sum_div_card,Finset.expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem avg_square (hne : S.Nonempty) (f : X → ℂ) :
    ‖𝔼 x ∈ S, f x‖^2 ≤ 𝔼 x ∈ S, ‖f x‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_avg_le f S) 2).trans ?_
  simpa only [mul_one,one_pow,Finset.expect_const hne] using
    (Finset.expect_mul_sq_le_sq_mul_sq S (fun i => ‖f i‖) (fun _ => 1))

theorem square_avg (S : Finset X) (f : X → ℂ) :
    ‖𝔼 i ∈ S, f i‖^2 = 𝔼 i ∈ S, 𝔼 j ∈ S, (f i * conj (f j)).re := by
  have he : conj (𝔼 i ∈ S, f i) = 𝔼 i ∈ S, conj (f i) := by
    simp only [Finset.expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]
  rw [← Complex.normSq_eq_norm_sq,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj,
    he,Finset.expect_mul_expect]
  simp only [Complex.re_expect]

theorem paired_average (hne : S.Nonempty) (T : Finset ℕ) (f : ℕ → X → ℂ) :
    ‖𝔼 i ∈ T, 𝔼 x ∈ S, f i x‖^2 ≤
      𝔼 i ∈ T, 𝔼 j ∈ T, (𝔼 x ∈ S, f i x * conj (f j x)).re := by
  rw [Finset.expect_comm]
  refine (avg_square hne _).trans_eq ?_
  simp only [square_avg,Complex.re_expect]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm ..

theorem find_pair {M : ℕ} (hne : S.Nonempty) (hm : 0 < M)
    (f : ℕ → X → ℂ) (hf : ∀ i x, ‖f i x‖ ≤ 1)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hcost : (M:ℝ)⁻¹+ε ≤ δ^2)
    (hbig : δ < ‖𝔼 i ∈ Finset.range M, 𝔼 x ∈ S, f i x‖) :
    ∃ i < M, ∃ j < i, ε < ‖𝔼 x ∈ S, f i x * conj (f j x)‖ := by
  by_contra! h
  have hM : (Finset.range M).Nonempty := ⟨0,Finset.mem_range.mpr hm⟩
  let g := fun i j => (𝔼 x ∈ S, f i x * conj (f j x)).re
  have h₀ (i j : ℕ) (hi : i < M) (hj : j < i) : g i j ≤ ε :=
    (Complex.re_le_norm _).trans (h _ hi _ hj)
  have hs (i j : ℕ) : g i j = g j i := by
    simp only [g,Complex.re_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    simp [Complex.mul_re,mul_comm]
  have hu (i : ℕ) (hi : i ∈ Finset.range M) :
      (𝔼 j ∈ Finset.range M, g i j) ≤ (M:ℝ)⁻¹+ε := by
    have he (j : ℕ) (hj : j ∈ Finset.range M) :
        g i j ≤ (if j = i then 1 else 0) + ε := by
      split
      · next hij =>
          subst j
          refine le_add_of_le_of_nonneg ?_ hε
          simp only [g,Complex.re_expect,Complex.mul_conj,Complex.normSq_eq_norm_sq,
            Complex.ofReal_re]
          exact Finset.expect_le hne fun x _ => pow_le_one₀ (norm_nonneg _) (hf _ _)
      · next hij =>
          rw [zero_add]
          rcases lt_or_gt_of_ne hij with h'|h'
          · exact h₀ _ _ (Finset.mem_range.mp hi) h'
          rw [hs]
          exact h₀ _ _ (Finset.mem_range.mp hj) h'
    refine (Finset.expect_le_expect he).trans_eq ?_
    rw [Finset.expect_add_distrib,Finset.expect_const hM,Finset.expect_eq_sum_div_card]
    simp [hi]
  have ht := (paired_average hne (Finset.range M) f).trans (Finset.expect_le hM hu)
  exact (pow_lt_pow_left₀ hbig hδ (by decide : 2 ≠ 0)).not_ge (ht.trans hcost)

end SarnakK.PrimeTransfer.MarkGraph.Weyl
