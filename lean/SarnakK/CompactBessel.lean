module

public import SarnakK.CompactFourier

/-!
# Counting characters close to one

On a common set of positive Haar measure, the real parts of all the
characters under consideration are at least one half. Orthogonality
bounds the size of every finite subfamily, hence of the entire family.
No dual enumeration or separation assumption is used.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CompactFourier
open MeasureTheory
open scoped Classical ComplexConjugate

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem wave_sum_square (s : Finset (G →ₜ* Circle)) :
    (∫ x, ‖∑ χ ∈ s, wave χ x‖ ^ 2 ∂μ) = (s.card : ℝ) := by
  have hi (χ ψ : G →ₜ* Circle) :
      Integrable (fun x => conj (wave χ x) * wave ψ x) μ := by
    have hc : Continuous (fun x => conj (wave χ x) * wave ψ x) :=
      (Complex.continuous_conj.comp (wave χ).continuous).mul (wave ψ).continuous
    exact integrableOn_univ.mp
      (hc.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)
  have he (x : G) : ((‖∑ χ ∈ s, wave χ x‖ ^ 2 : ℝ) : ℂ) =
      ∑ χ ∈ s, ∑ ψ ∈ s, conj (wave χ x) * wave ψ x := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, map_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_finsetSum _ (fun χ _ => integrable_finsetSum _ fun ψ _ => hi χ ψ)]
  calc
    _ = ∑ _χ ∈ s, (1 : ℂ) := by
      refine Finset.sum_congr rfl ?_
      intro χ hχ
      rw [integral_finsetSum _ (fun ψ _ => hi χ ψ)]
      change (∑ ψ ∈ s, coeff μ (wave ψ) χ) = 1
      simp [coeff_wave, hχ]
    _ = _ := by simp

theorem near_one_card {E : Set G} (hE : MeasurableSet E) (hpos : 0 < μ.real E)
    (s : Finset (G →ₜ* Circle))
    (h : ∀ χ ∈ s, ∀ x ∈ E, ‖(χ x : ℂ) - 1‖ ≤ 1 / 2) :
    (s.card : ℝ) ≤ 4 / μ.real E := by
  let f (x : G) := ‖∑ χ ∈ s, wave χ x‖ ^ 2
  have hc : Continuous f :=
    (continuous_finsetSum (f := fun χ x => wave χ x) s
      (fun χ _ => (wave χ).continuous)).norm.pow 2
  have hi : Integrable f μ := integrableOn_univ.mp
    (hc.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)
  have hlo (x : G) (hx : x ∈ E) : ((s.card : ℝ) / 2) ^ 2 ≤ f x := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc
      _ = ∑ _χ ∈ s, (1 : ℝ) / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ χ ∈ s, (wave χ x).re := by
        refine Finset.sum_le_sum ?_
        intro χ hχ
        have hr := neg_le_of_abs_le ((Complex.abs_re_le_norm ((χ x : ℂ) - 1)).trans
          (h χ hχ x hx))
        rw [Complex.sub_re, Complex.one_re] at hr
        change 1 / 2 ≤ (χ x : ℂ).re
        linarith
      _ = (∑ χ ∈ s, wave χ x).re := by rw [Complex.re_sum]
      _ ≤ _ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hb : ((s.card : ℝ) / 2) ^ 2 * μ.real E ≤ (s.card : ℝ) := by
    calc
      _ ≤ ∫ x in E, f x ∂μ :=
        setIntegral_ge_of_const_le_real hE (measure_ne_top μ E) hlo hi.integrableOn
      _ ≤ ∫ x, f x ∂μ :=
        setIntegral_le_integral hi (Filter.Eventually.of_forall fun x => sq_nonneg _)
      _ = _ := wave_sum_square μ s
  rw [le_div_iff₀ hpos]
  rcases (Nat.cast_nonneg (α := ℝ) s.card).eq_or_lt with h0 | hp
  · rw [← h0, zero_mul]
    norm_num
  apply le_of_mul_le_mul_left _ hp
  linarith only [hb]

theorem near_one_count {E : Set G} (hE : MeasurableSet E) (hpos : 0 < μ.real E)
    (S : Set (G →ₜ* Circle))
    (h : ∀ χ ∈ S, ∀ x ∈ E, ‖(χ x : ℂ) - 1‖ ≤ 1 / 2) :
    S.Finite ∧ (S.ncard : ℝ) ≤ 4 / μ.real E := by
  have hb (s : Finset (G →ₜ* Circle)) (hs : (s : Set _) ⊆ S) :
      (s.card : ℝ) ≤ 4 / μ.real E :=
    near_one_card μ hE hpos s (fun χ hχ => h χ (hs hχ))
  have hf : S.Finite := by
    by_contra hn
    obtain ⟨n,hn'⟩ := exists_nat_gt (4 / μ.real E)
    obtain ⟨s,hs,he⟩ := Set.Infinite.exists_subset_card_eq hn n
    have hh := hb s hs
    rw [he] at hh
    exact hn'.not_ge hh
  refine ⟨hf,?_⟩
  rw [Set.ncard_eq_toFinset_card S hf]
  exact hb hf.toFinset (fun _ hx => hf.mem_toFinset.mp hx)

end SarnakK.CompactFourier
