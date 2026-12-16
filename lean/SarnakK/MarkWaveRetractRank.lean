module

public import Mathlib

/-!
# Dimension bound for split immersions missing a line

At the origin the derivative of a smooth map admitting a smooth
left inverse is injective. If the source had at least the target
dimension, the map would therefore be open at the origin.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open Filter Topology MvPolynomial
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

theorem retract_open {F : (I → ℝ) → (J → ℝ)} {T : (J → ℝ) → (I → ℝ)}
    (hf : ContDiff ℝ 1 F) (ht : ContDiff ℝ 1 T) (he : T ∘ F = id)
    (hd : Fintype.card J ≤ Fintype.card I) : Set.range F ∈ 𝓝 (F 0) := by
  have hf' := hf.contDiffAt (x := 0) |>.hasStrictFDerivAt one_ne_zero
  have ht' := ht.contDiffAt (x := F 0) |>.hasStrictFDerivAt one_ne_zero
  have hp := ht'.hasFDerivAt.comp 0 hf'.hasFDerivAt
  rw [he] at hp
  have hh := hp.unique (hasFDerivAt_id (𝕜 := ℝ) 0)
  have hinj : Function.Injective (fderiv ℝ F 0) := by
    apply Function.LeftInverse.injective (g := fderiv ℝ T (F 0))
    exact fun x => DFunLike.congr_fun hh x
  have hr : (fderiv ℝ F 0).range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) ?_
    rw [LinearMap.finrank_range_of_inj (f := (fderiv ℝ F 0).toLinearMap) hinj]
    simpa only [Module.finrank_pi] using hd
  rw [← hf'.map_nhds_eq_of_surj hr]
  exact Filter.range_mem_map

theorem retract_rank [DecidableEq J] {F : (I → ℝ) → (J → ℝ)} {T : (J → ℝ) → (I → ℝ)}
    (hf : ContDiff ℝ 1 F) (ht : ContDiff ℝ 1 T) (he : T ∘ F = id)
    (hz : F 0 = 0) (j : J) (h : ∀ t : ℝ, Pi.single j t ∈ Set.range F → t = 0) :
    Fintype.card I < Fintype.card J := by
  by_contra! hd
  have hr := retract_open hf ht he hd
  rw [hz] at hr
  have hh : Tendsto (fun t : ℝ => (Pi.single j t : J → ℝ)) (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [Pi.single_zero] using
      (continuous_single (A := fun _ : J => ℝ) j).tendsto 0
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,ht',ht''⟩ := (hn.and (hh.eventually (eventually_mem_set.mpr hr))).exists
  exact ht' (h t ht'')

theorem contDiff_poly_eval {A : Type} (p : MvPolynomial A ℚ)
    {X : (I → ℝ) → A → ℝ} (hx : ∀ j, ContDiff ℝ 1 (fun x => X x j)) :
    ContDiff ℝ 1 (fun x => p.eval₂ (algebraMap ℚ ℝ) (X x)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact contDiff_const
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p a hp => simp only [eval₂_mul,eval₂_X]; exact hp.mul (hx a)

end SarnakK.PrimeTransfer.MarkWave
