module

public import SarnakK.Packing

/-!
# Uniform row lengths in residue observations

The translation of a short box, its set of sites, the ideal and the
residue class may all depend on the scale. Subtract one actual site of
the row. The other sites inject into the nonzero ideal points in the
difference box, so the packing estimate loses just one point. In
particular no estimate for a large chosen representative is needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Metric
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]

/-- Any subset of one coset satisfies the same packing bound. -/
theorem coset_packing (e : Coordinates K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {V : Type} (v : V → 𝓞 K), Function.Injective v →
      (∀ x y j, |(e (v x - v y) j : ℝ)| ≤ R) →
      ∀ (I : Ideal (𝓞 K)), I ≠ ⊥ → ∀ S : Finset V,
      (∀ x ∈ S, ∀ y ∈ S, v x - v y ∈ I) →
      (S.card : ℝ) ≤ 1 + C * R ^ Module.finrank ℚ K / (Ideal.absNorm I : ℝ) := by
  let Ω := closedBall (0 : Fin (Module.finrank ℚ K) → ℝ) 1
  have hΩ : Bornology.IsBounded Ω := isBounded_closedBall
  obtain ⟨C, hC, hpack⟩ := ideal_packing e Ω hΩ 1 0 one_ne_zero
  refine ⟨C, hC, ?_⟩
  filter_upwards [hpack, eventually_gt_atTop (0 : ℝ)] with R hR hpos
  intro V v hv hdiam I hI S hS
  let T := (region e Ω R).filter (fun n => n ≠ 0 ∧ n ∈ I)
  have hT : (T.card : ℝ) ≤ C * R ^ Module.finrank ℚ K / (Ideal.absNorm I : ℝ) := by
    simpa only [T, one_mul, add_zero] using hR I hI
  obtain h | ⟨y, hy⟩ := S.eq_empty_or_nonempty
  · rw [h, Finset.card_empty, Nat.cast_zero]
    positivity
  have hinj : (S.erase y).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun x => v x - v y) ?_ ?_
    · intro x hx
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
      refine Finset.mem_filter.mpr ⟨(mem_region e Ω hΩ hpos _).mpr ?_,
        sub_ne_zero.mpr (hv.ne hne), hS x hmem y hy⟩
      unfold Ω
      rw [mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, one_mul]
      exact hdiam x y j
    · intro x _ u _ he
      have h : v x + -v y = v u + -v y := by simpa only [sub_eq_add_neg] using he
      exact hv (add_right_cancel h)
  rw [← Finset.card_erase_add_one hy, Nat.cast_add, Nat.cast_one, add_comm]
  exact add_le_add le_rfl ((Nat.cast_le.mpr hinj).trans hT)

/-- Uniform row bound for an arbitrary integral ideal, with arbitrary
origin and no restriction on the ideal class. -/
theorem ideal_rows (e : Coordinates K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {V : Type} [Fintype V] (v : V → 𝓞 K), Function.Injective v →
      (∀ x y j, |(e (v x - v y) j : ℝ)| ≤ R) →
      ∀ (I : Ideal (𝓞 K)), I ≠ ⊥ → ∀ z : 𝓞 K ⧸ I,
      ((Finset.univ.filter (fun x => z = Ideal.Quotient.mk I (v x))).card : ℝ) ≤
        1 + C * R ^ Module.finrank ℚ K / (Ideal.absNorm I : ℝ) := by
  obtain ⟨C, hC, hpack⟩ := coset_packing e
  refine ⟨C, hC, ?_⟩
  filter_upwards [hpack] with R hR
  intro V _ v hv hdiam I hI z
  refine hR v hv hdiam I hI _ ?_
  intro x hx y hy
  exact Ideal.Quotient.eq.mp
    ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)

end SarnakK
