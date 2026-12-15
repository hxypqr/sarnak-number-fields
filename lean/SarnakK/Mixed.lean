module

public import SarnakK.Field
public import SarnakK.Sieve

/-!
# Periodic approximation of mixed affine correlations

We first work on an arbitrary finite window. The discarded set is a union
over the indices of the forms. The bound is independent of the chosen
finite family of ideals, and no mutual coprimality of their norms is used.
-/

@[expose] public section
namespace SarnakK
open Filter Topology
open scoped Classical NumberField

variable {K ι : Type} [Field K] [NumberField K]

/-- Apply a finite square sieve only at a Möbius coordinate. -/
noncomputable def mask (P : Finset (Ideal (𝓞 K))) (w : Weight) (x : 𝓞 K) : ℝ :=
  match w with
  | .mobius => sieve P x
  | .liouville => 1

omit [NumberField K] in
theorem mask_bound (P : Finset (Ideal (𝓞 K))) (w : Weight) (x : 𝓞 K) :
    |mask P w x| ≤ 1 := by
  cases w with
  | mobius => exact abs_sieve_le_one P x
  | liouville => simp [mask]

theorem mask_periodic (P : Finset (Ideal (𝓞 K))) (w : Weight) (a b : 𝓞 K) :
    PeriodicWeight (fun n => (mask P w (a*n+b) : ℂ)) := by
  cases w with
  | mobius => exact sieve_periodic P a b
  | liouville => exact ⟨1, Nat.one_pos, fun _ _ => rfl⟩

/-- Zeroes of the form never need to be excluded. Both weights vanish there. -/
abbrev largeSquare (P : Finset (Ideal (𝓞 K))) (x : 𝓞 K) : Prop :=
  x ≠ 0 ∧ ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ I ≠ 1 ∧ I ∉ P ∧ x ∈ I ^ 2

lemma weight_eq_mask (P : Finset (Ideal (𝓞 K))) (w : Weight) (x : 𝓞 K)
    (h : ¬largeSquare P x) :
    weight w x = mask P w x * weight .liouville x := by
  cases w with
  | liouville => simp [mask]
  | mobius =>
    rw [mul_comm]
    by_contra hne
    exact h (sieve_error P x hne)

noncomputable def sievedMultiplier (s : Finset ι) (a b : ι → 𝓞 K)
    (c : 𝓞 K → ℂ) (w : ι → Weight) (P : Finset (Ideal (𝓞 K))) (n : 𝓞 K) : ℂ :=
  c n * ∏ i ∈ s, (mask P (w i) (a i * n + b i) : ℂ)

lemma sievedMultiplier_periodic (s : Finset ι) (a b : ι → 𝓞 K)
    (c : 𝓞 K → ℂ) (hc : PeriodicWeight c) (w : ι → Weight) (P : Finset (Ideal (𝓞 K))) :
    PeriodicWeight (sievedMultiplier s a b c w P) :=
  hc.mul (PeriodicWeight.prod s (fun i n => (mask P (w i) (a i * n + b i) : ℂ))
    (fun i _ => mask_periodic P (w i) (a i) (b i)))

noncomputable def mixedTerm (s : Finset ι) (a b : ι → 𝓞 K)
    (c : 𝓞 K → ℂ) (w : ι → Weight) (n : 𝓞 K) : ℂ :=
  c n * ((∏ i ∈ s, weight (w i) (a i * n + b i) : ℝ) : ℂ)

noncomputable def sievedTerm (s : Finset ι) (a b : ι → 𝓞 K)
    (c : 𝓞 K → ℂ) (w : ι → Weight) (P : Finset (Ideal (𝓞 K))) (n : 𝓞 K) : ℂ :=
  mixedTerm s a b (sievedMultiplier s a b c w P) (fun _ => .liouville) n

lemma mixed_eq_sieved (s : Finset ι) (a b : ι → 𝓞 K)
    (c : 𝓞 K → ℂ) (w : ι → Weight) (P : Finset (Ideal (𝓞 K))) (n : 𝓞 K)
    (h : ∀ i ∈ s, ¬largeSquare P (a i * n + b i)) :
    mixedTerm s a b c w n = sievedTerm s a b c w P n := by
  have heq : (∏ i ∈ s, weight (w i) (a i * n + b i)) =
      ∏ i ∈ s, mask P (w i) (a i * n + b i) * weight .liouville (a i * n + b i) :=
    Finset.prod_congr rfl (fun i hi => weight_eq_mask P (w i) (a i * n + b i) (h i hi))
  unfold sievedTerm mixedTerm sievedMultiplier
  rw [heq, Finset.prod_mul_distrib, Complex.ofReal_mul, Complex.ofReal_prod, mul_assoc]

lemma term_bound (s : Finset ι) (a b : ι → 𝓞 K)
    (c : 𝓞 K → ℂ) (w : ι → Weight) (n : 𝓞 K) :
    ‖mixedTerm s a b c w n‖ ≤ ‖c n‖ := by
  rw [mixedTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
    (fun _ _ => abs_nonneg _) (fun i _ => abs_weight_le_one _ _))

lemma sieve_term_bound (s : Finset ι) (a b : ι → 𝓞 K)
    (c : 𝓞 K → ℂ) (w : ι → Weight) (P : Finset (Ideal (𝓞 K))) (n : 𝓞 K) :
    ‖sievedTerm s a b c w P n‖ ≤ ‖c n‖ := by
  refine (term_bound s a b (sievedMultiplier s a b c w P) (fun _ => .liouville) n).trans ?_
  rw [sievedMultiplier, norm_mul, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
    (fun _ _ => norm_nonneg _) (fun i _ => ?_))
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact mask_bound _ _ _

theorem mixed_error (F : Finset (𝓞 K)) (s : Finset ι) (a b : ι → 𝓞 K)
    (c : 𝓞 K → ℂ) {M : ℝ} (hM : 0 < M) (hb : ∀ n, ‖c n‖ ≤ M)
    (w : ι → Weight) (P : Finset (Ideal (𝓞 K))) {E : ℝ}
    (he : ∀ i ∈ s, ((F.filter (fun n => largeSquare P (a i * n + b i))).card : ℝ) ≤ E) :
    ‖(∑ n ∈ F, mixedTerm s a b c w n) - ∑ n ∈ F, sievedTerm s a b c w P n‖ ≤
      (s.card : ℝ) * E * (2 * M) := by
  let B (i : ι) := F.filter (fun n => largeSquare P (a i * n + b i))
  let U := s.biUnion B
  let u (n : 𝓞 K) := mixedTerm s a b c w n - sievedTerm s a b c w P n
  have hu : U ⊆ F := by
    intro n hn
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hn
    exact (Finset.mem_filter.mp hi).1
  have hzero (n : 𝓞 K) (hn : n ∈ F) (hnot : n ∉ U) : u n = 0 := by
    refine sub_eq_zero.mpr (mixed_eq_sieved s a b c w P n (fun i hi hbad => hnot ?_))
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hn, hbad⟩⟩
  have hcard : (U.card : ℝ) ≤ s.card * E := by
    calc
      _ ≤ ∑ i ∈ s, ((B i).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := s) (t := B))
      _ ≤ ∑ _i ∈ s, E := Finset.sum_le_sum he
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  change ‖∑ n ∈ F, u n‖ ≤ _
  rw [← Finset.sum_subset hu hzero]
  calc
    _ ≤ ∑ n ∈ U, ‖u n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ U, 2 * M := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add ((term_bound s a b c w n).trans (hb n))
        ((sieve_term_bound s a b c w P n).trans (hb n)))
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

end SarnakK
