module

public import SarnakK.SignBridgeLineExpansion
public import SarnakK.SignBridgePatternSum

/-!
# Removing the torus in the line expansion
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology DifferenceLaw

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {N k s : ℕ} {f : 𝓞 K → ℂ}

theorem unwrapped (hf : ∀ y, y ∉ cube e N → f y = 0)
    {x : 𝓞 K} (hx : x ∈ cube e N) {a : 𝓞 K} (ha : ∀ i, (e a i).natAbs ≤ N) :
    extendZero (cube e N) (reduceMod K (period N)).toAddMonoidHom f
      (reduceMod K (period N) (x+a)) = f (x+a) := by
  by_cases h : x+a ∈ cube e N
  · exact extendZero_apply (preservesDiff_cube e (show 2*N ≤ period N by unfold period; omega)) f h
  rw [hf _ h]
  by_contra he
  obtain ⟨y,hy,hy'⟩ := extendZero_support he
  have hz : y - (x+a) = 0 := by
    apply reduceMod_zero_of_small e (q := period N)
    · rw [map_sub,sub_eq_zero]; exact hy'
    intro i
    have hx' := (mem_cube_coords _ _ _).mp hx i
    have hy'' := (mem_cube_coords _ _ _).mp hy i
    have ha' := ha i
    rw [map_sub,map_add,Pi.sub_apply,Pi.add_apply,period]
    omega
  exact h (sub_eq_zero.mp hz ▸ hy)

set_option maxHeartbeats 600000 in
theorem corners_sum [Fintype (ModRing K (period N))] (w : Fin s → Flag k)
    (hf : ∀ y, y ∉ cube e N → f y = 0) {a : 𝓞 K}
    (ha : ∀ ω i, (e (coeff w ω • a) i).natAbs ≤ N) :
    (∑ x, corners w (extendZero (cube e N) (reduceMod K (period N)).toAddMonoidHom f)
         (reduceMod K (period N) a) x) = ∑ x ∈ cube e N, pattern (coeff w) f a x := by
  let ρ := (reduceMod K (period N)).toAddMonoidHom
  let B := cube e N
  let F := extendZero B ρ f
  have hB : PreservesDiff B ρ := preservesDiff_cube e (show 2*N ≤ period N by unfold period; omega)
  calc
    _ = ∑ x ∈ B.image ρ, corners w F (ρ a) x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      have hz : F x = 0 := by
        by_contra hn
        exact hx (Finset.mem_image.mpr (extendZero_support hn))
      exact Finset.prod_eq_zero (Finset.mem_univ ∅) (by rw [coeff_empty,zero_smul,
        add_zero,hz,vertexConj_zero])
    _ = _ := by
      rw [Finset.sum_image hB.injOn]
      refine Finset.sum_congr rfl fun x hx => ?_
      unfold corners pattern
      refine Finset.prod_congr rfl fun ω _ => congrArg (vertexConj ω.card) ?_
      rw [← map_zsmul,← map_add]
      exact unwrapped hf hx (ha ω)

theorem line_exact (hk : 0 < k) [Fintype (ModRing K (period N))]
    (hf : ∀ y, y ∉ cube e N → f y = 0) {a : 𝓞 K}
    (ha : ∀ w : Fin s → Flag k, ∀ ω i, (e (coeff w ω • a) i).natAbs ≤ N) :
    mixed (List.replicate s (lineMod N hk a))
      (extendZero (cube e N) (reduceMod K (period N)).toAddMonoidHom f) =
      𝔼 w : Fin s → Flag k,
        (∑ x ∈ cube e N, pattern (coeff w) f a x).re / (period N : ℝ)^dK := by
  rw [lineMod,line_expansion]
  refine Finset.expect_congr rfl fun w _ => ?_
  rw [Fintype.expect_eq_sum_div_card,← Complex.re_sum,corners_sum w hf (ha w),
    card_modRing,Nat.cast_pow]

end SarnakK.PrimeTransfer.MarkWave.Short
