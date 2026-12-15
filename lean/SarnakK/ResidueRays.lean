module

public import SarnakK.TorsionAction

/-!
# Positive rays in every integral residue class

Round in the actual mixed archimedean space of K. The covering radius
of a coset is independent of its representative. After positive
rescaling this gives density of the rays in that coset.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Frequency
open NumberField SarnakK.ColourMatrix
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

abbrev arch (K : Type) [Field K] [NumberField K] :
    𝓞 K →+* mixedEmbedding.mixedSpace K :=
  (mixedEmbedding K).comp (algebraMap (𝓞 K) K)

theorem arch_round (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ x : mixedEmbedding.mixedSpace K, ∃ p : 𝓞 K, ‖x - arch K p‖ ≤ C := by
  let B := mixedEmbedding.latticeBasis K
  refine ⟨∑ i, ‖B i‖,?_⟩
  intro x
  have hm : (ZSpan.floor B x).val ∈ mixedEmbedding.integerLattice K :=
    (mixedEmbedding.mem_span_latticeBasis K).mp (ZSpan.floor B x).property
  obtain ⟨p,hp⟩ := hm
  change arch K p = (ZSpan.floor B x).val at hp
  refine ⟨p,?_⟩
  rw [hp]
  exact ZSpan.norm_fract_le B x

theorem coset_round {b : ℕ} (hb : 0 < b) :
    ∃ C : ℝ, ∀ c : 𝓞 K, ∀ x : mixedEmbedding.mixedSpace K,
      ∃ p : 𝓞 K, reduceLabel K b p = reduceLabel K b c ∧ ‖x - arch K p‖ ≤ C := by
  obtain ⟨C,hC⟩ := arch_round K
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  refine ⟨(b : ℝ) * C,?_⟩
  intro c x
  let y := (b : ℝ)⁻¹ • (x - arch K c)
  obtain ⟨p,hp⟩ := hC y
  refine ⟨c + b • p,?_,?_⟩
  · apply Ideal.Quotient.eq.mpr
    rw [add_sub_cancel_left, nsmul_eq_mul]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  · have he : x - arch K (c + b • p) = (b : ℝ) • (y - arch K p) := by
      rw [map_add, map_nsmul, smul_sub, show (b : ℝ) • y = x - arch K c from
        smul_inv_smul₀ hb'.ne' _, Nat.cast_smul_eq_nsmul]
      abel
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hb']
    exact mul_le_mul_of_nonneg_left hp hb'.le

theorem coset_rays {b : ℕ} (hb : 0 < b) (c : 𝓞 K)
    (x : mixedEmbedding.mixedSpace K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : 𝓞 K) (r : ℝ), reduceLabel K b p = reduceLabel K b c ∧ 0 < r ∧
      dist (r • arch K p) x < ε := by
  obtain ⟨C,hC⟩ := coset_round (K := K) hb
  let t := |C| / ε + 1
  have ht : 0 < t := by unfold t; positivity
  have hc : C < t * ε := by
    unfold t
    rw [add_mul, div_mul_cancel₀ _ hε.ne', one_mul]
    exact lt_of_le_of_lt (le_abs_self C) (lt_add_of_pos_right _ hε)
  obtain ⟨p,hp,hp'⟩ := hC c (t • x)
  refine ⟨p,t⁻¹,hp,inv_pos.mpr ht,?_⟩
  rw [dist_comm,dist_eq_norm, show x - t⁻¹ • arch K p = t⁻¹ • (t • x - arch K p) by
    rw [smul_sub, inv_smul_smul₀ ht.ne'], norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr ht), ← div_eq_inv_mul, div_lt_iff₀ ht, mul_comm ε]
  exact hp'.trans_lt hc

end SarnakK.Frequency
