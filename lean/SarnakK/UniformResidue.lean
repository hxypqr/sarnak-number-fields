module

public import SarnakK.Field

/-!
# From complete residue periods to ordinary windows

Average the translation estimate over a transversal. At every site each
residue then occurs exactly once. The estimate is uniform in the bounded
test, for a fixed quotient. Centering at each site also handles windows
of density zero without dividing by their cardinality.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology MeasureTheory
open scoped BigOperators Classical NumberField

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype H]
  {A : ℝ → Finset G} {W : ℝ → ℝ}

/-- The test may vary with the size of the window. -/
theorem RegularWindows.uniform_quotient (reg : RegularWindows A W)
    (q : G →+ H) (hq : Function.Surjective q)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ g : H → ℝ, (∀ z, |g z| ≤ B) →
      |∑ n ∈ A R, (g (q n) - 𝔼 z, g z)| ≤ ε * W R := by
  choose v hv using hq
  have hs : ∀ᶠ R in atTop, ∀ z ∈ (Finset.univ : Finset H),
      ∀ u : G → ℝ, (∀ n, |u n| ≤ 1) →
      |(∑ n ∈ A R, u (n + v z)) - ∑ n ∈ A R, u n| ≤ ε / B * W R :=
    (eventually_all_finset _).mpr fun z _ => reg.shift (v z) _ (div_pos hε hB)
  filter_upwards [hs] with R hR
  intro g hg
  let d (z : H) := (∑ n ∈ A R, g (q n)) - ∑ n ∈ A R, g (q (n + v z))
  have hd (z : H) : |d z| ≤ ε * W R := by
    have hu (n : G) : |g (q n) / B| ≤ 1 := by
      rw [abs_div, abs_of_pos hB, div_le_one hB]
      exact hg _
    have h := hR z (Finset.mem_univ _) (fun n => g (q n) / B) hu
    rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div, abs_div, abs_of_pos hB,
      div_le_iff₀ hB, abs_sub_comm] at h
    exact h.trans_eq (by field_simp)
  have he (n : G) : (𝔼 z, g (q (n + v z))) = 𝔼 z, g z := by
    simp only [map_add, hv]
    exact Fintype.expect_equiv (Equiv.addLeft (q n)) _ _ (fun _ => rfl)
  have heq : (∑ n ∈ A R, (g (q n) - 𝔼 z, g z)) = 𝔼 z, d z := by
    unfold d
    rw [Finset.sum_sub_distrib, Finset.expect_sub_distrib, Fintype.expect_const,
      Finset.expect_sum_comm]
    simp only [he]
  rw [heq, abs_le]
  exact ⟨(Fintype.expect_const (ι := H) (-(ε * W R))).symm.le.trans
      (Finset.expect_le_expect fun z _ => (abs_le.mp (hd z)).1),
    Finset.expect_le Finset.univ_nonempty fun z _ => (abs_le.mp (hd z)).2⟩

variable {K : Type} [Field K]

/-- All finite ideal quotients, including composite and nonprincipal ideals. -/
theorem uniform_residue {S : ℝ → Finset (𝓞 K)} (reg : RegularWindows S W)
    (I : Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ I)] (g : (𝓞 K ⧸ I) → ℝ) :
    Tendsto (fun R : ℝ =>
      (∑ n ∈ S R, (g (Ideal.Quotient.mk I n) - 𝔼 z, g z)) / W R) atTop (𝓝 0) := by
  let B := 1 + ∑ z, |g z|
  have hB : 0 < B := by unfold B; positivity
  have hg (z) : |g z| ≤ B :=
    (Finset.single_le_sum (f := fun x => |g x|) (fun x _ => abs_nonneg _)
      (Finset.mem_univ z)).trans (le_add_of_nonneg_left zero_le_one)
  have hq : Function.Surjective (Ideal.Quotient.mk I).toAddMonoidHom :=
    fun z => ⟨Quotient.out z, Ideal.Quotient.mk_out z⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [reg.pos, reg.uniform_quotient _ hq hB (half_pos hε)] with R hR h
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hR, div_lt_iff₀ hR]
  exact (h g hg).trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hR)

variable [NumberField K]

/-- Ordinary averages in any fixed Jordan region in integral coordinates. -/
theorem region_uniform_residue (e : Coordinates K)
    (Ω : Set (Fin (Module.finrank ℚ K) → ℝ))
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (I : Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ I)] (g : (𝓞 K ⧸ I) → ℝ) :
    Tendsto (fun R : ℝ => (∑ n ∈ region e Ω R,
      (g (Ideal.Quotient.mk I n) - 𝔼 z, g z)) / R ^ Module.finrank ℚ K) atTop (𝓝 0) :=
  uniform_residue (regular_region e Ω hΩ hb) I g

end SarnakK
