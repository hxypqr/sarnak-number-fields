module

public import SarnakK.RowSignScale

/-!
# From equal-sized batches to measures with small atoms
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

open NumberField PrimeTransfer

/-- At most T-1 values can exceed the bound on all T-element batches. -/
theorem weighted_of_batches {ι : Type} [Fintype ι] (w b : ι → ℝ)
    {T : ℕ} {δ A : ℝ} (hT : 0 < T) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (ha : ∀ i, w i ≤ δ) (hb : ∀ i, b i ≤ 1)
    (hA : 0 ≤ A) (h : ∀ s : Finset ι, s.card = T → (𝔼 i : ↥s, b i.val) ≤ A) :
    (∑ i, w i * b i) ≤ A + δ*T := by
  let bad := Finset.univ.filter (fun i => A < b i)
  have hδ : 0 ≤ δ := by
    by_contra! hn
    have he : (∑ i, w i) ≤ 0 := Finset.sum_nonpos fun i _ => (ha i).trans hn.le
    linarith
  have hcount : bad.card < T := by
    by_contra! hc
    obtain ⟨s,hs',he⟩ := Finset.exists_subset_card_eq hc
    have hp : 0 < Fintype.card ↥s := by rw [Fintype.card_coe,he]; exact hT
    have : Nonempty ↥s := Fintype.card_pos_iff.mp hp
    have hlt : (∑ _i : ↥s, A) < ∑ i : ↥s, b i.val :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
        (Finset.mem_filter.mp (hs' i.property)).2
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] at hlt
    exact (h s he).not_gt (by
      rw [Fintype.expect_eq_sum_div_card,lt_div_iff₀ (by positivity)]
      exact hlt)
  calc
    _ ≤ ∑ i, (w i * A + if A < b i then δ else 0) := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact (mul_le_of_le_one_right (hw i) (hb i)).trans
          ((ha i).trans (le_add_of_nonneg_left (mul_nonneg (hw i) hA)))
      · rename_i hn
        rw [add_zero]
        exact mul_le_mul_of_nonneg_left (le_of_not_gt hn) (hw i)
    _ = A + δ*bad.card := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,hs,one_mul,← Finset.sum_filter,
        Finset.sum_const,nsmul_eq_mul,mul_comm _ δ]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hcount.le) hδ) _

theorem complexBoxUniformity_abs_le_one {G : Type} [AddCommGroup G]
    (B : Finset G) (s : ℕ) (f : G → ℂ) (hf : ∀ x ∈ B, ‖f x‖ ≤ 1) :
    |complexBoxUniformity B s f| ≤ 1 := by
  have hv (n : ℕ) (x : G) : ‖vertexConj n (f x)‖ = ‖f x‖ := by
    unfold vertexConj
    split <;> simp
  have hc : |complexCubeSum B s f| ≤ ((cubesIn B s).card : ℝ) := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    simp only [norm_prod,hv]
    exact (Finset.sum_le_sum (s := cubesIn B s) (g := fun _ => (1:ℝ)) fun p hp =>
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun ω _ =>
        hf _ ((Finset.mem_filter.mp hp).2 ω))).trans_eq (by simp)
  unfold complexBoxUniformity
  refine (Real.abs_rpow_le_abs_rpow _ _).trans (Real.rpow_le_one (abs_nonneg _) ?_
    (by positivity))
  rw [abs_div,Nat.abs_cast]
  by_cases h : (cubesIn B s).card = 0
  · simp [h]
  exact (div_le_one (by positivity)).mpr hc

theorem sliceAverage_le_one {K : Type} [Field K] [NumberField K]
    (B : Finset (𝓞 K)) (p : 𝓞 K) [Fintype (LatticeClass p)] (s : ℕ)
    (f : 𝓞 K → ℂ) (hp : p ≠ 0) (hf : ∀ x ∈ B, ‖f x‖ ≤ 1) :
    sliceAverage B p s f ≤ 1 := by
  unfold sliceAverage
  conv_rhs => rw [← Fintype.expect_const (ι := LatticeClass p) (1:ℝ)]
  refine Finset.expect_le_expect fun r _ => ?_
  have h := complexBoxUniformity_abs_le_one (sliceSupport B p r) s
    (fun u => f (slicePoint B p r u)) (fun u hu => hf _ ((mem_sliceSupport _ _ _ hp u).mp hu))
  exact (le_abs_self _).trans (by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h)

theorem sliceAverage_nonneg {K : Type} [Field K] [NumberField K]
    (B : Finset (𝓞 K)) (p : 𝓞 K) [Fintype (LatticeClass p)] (s : ℕ)
    (f : 𝓞 K → ℂ) : 0 ≤ sliceAverage B p (s+1) f := by
  apply Finset.expect_nonneg
  intro r _
  rw [pow_succ (2 : ℕ),pow_mul]
  exact sq_nonneg _

end SarnakK
