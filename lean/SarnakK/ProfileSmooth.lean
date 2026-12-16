module

public import SarnakK.ProfileWindow
public import SarnakK.SmoothSlice
public import SarnakK.CompactCurves

/-!
# Smoothness of the entire radial profile

On a compact neighbourhood of a representative, one finite sum
works for every radius. Its derivatives descend through the open
quotient map. Joint continuity of the derivatives gives smoothness
in the supremum norm on the compact quotient.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Topology Filter
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

theorem profile_pointwise (τ : ↥(normOne K) →ₜ* Circle)
    (W : C(V, ℂ)) (hW : HasCompactSupport W) (hw : ContDiff ℝ ∞ W)
    {r : ℝ} (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → r ≤ mixedEmbedding.norm z)
    (z : AngQuot K) : ContDiff ℝ ∞ (fun t => radialProfile τ W hW t z) := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (normUnits K).range z
  obtain ⟨E,hE⟩ := radialProfile_window W hW hr hs
    (show IsCompact ({u} : Set ↥(normOne K)) from isCompact_singleton)
  rw [show (fun t => radialProfile τ W hW t (QuotientGroup.mk' (normUnits K).range u)) =
      fun t => ∑ e ∈ E, CompactFourier.wave τ⁻¹ (u * normUnits K e) *
        sliceValue W t (u * normUnits K e) from funext fun t => hE τ t u rfl]
  exact ContDiff.sum (fun e _ => contDiff_const.mul (sliceValue_smooth W hw hr hs _))

theorem profile_deriv_continuous (τ : ↥(normOne K) →ₜ* Circle)
    (W : C(V, ℂ)) (hW : HasCompactSupport W) (hw : ContDiff ℝ ∞ W)
    {r : ℝ} (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → r ≤ mixedEmbedding.norm z)
    (n : ℕ) : Continuous (fun p : ℝ × AngQuot K =>
      iteratedDeriv n (fun t => radialProfile τ W hW t p.2) p.1) := by
  let q := QuotientGroup.mk' (normUnits K).range
  have hq : Continuous q := QuotientGroup.continuous_mk
  have ho : IsOpenMap q := QuotientGroup.isOpenMap_coe (N := (normUnits K).range)
  have hid : IsOpenMap (id : ℝ → ℝ) := by
    intro s hs
    rw [Set.image_id]
    exact hs
  have hprod : IsQuotientMap (Prod.map (id : ℝ → ℝ) q) :=
    (hid.prodMap ho).isQuotientMap (continuous_id.prodMap hq) (by
      rintro ⟨a,b⟩
      obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (normUnits K).range b
      exact ⟨(a,x),Prod.ext rfl hx⟩)
  apply hprod.continuous_iff.mpr
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨A,hA,hp⟩ := exists_compact_mem_nhds p.2
  obtain ⟨E,hE⟩ := radialProfile_window W hW hr hs hA
  let v (e : (𝓞 K)ˣ) (x : ↥(normOne K)) := x * normUnits K e
  have hc : Continuous (fun y : ℝ × ↥(normOne K) => ∑ e ∈ E,
      CompactFourier.wave τ⁻¹ (v e y.2) *
        iteratedDeriv n (fun t => sliceValue W t (v e y.2)) y.1) := by
    refine continuous_finsetSum _ ?_
    intro e _
    have hv : Continuous (fun y : ℝ × ↥(normOne K) => v e y.2) :=
      continuous_snd.mul continuous_const
    exact ((CompactFourier.wave τ⁻¹).continuous.comp hv).mul
      ((sliceValue_continuous W hw hr hs n).comp (continuous_fst.prodMk hv))
  refine hc.continuousAt.congr_of_eventuallyEq ?_
  have hmem : (fun y : ℝ × ↥(normOne K) => y.2) ⁻¹' A ∈ 𝓝 p :=
    continuous_snd.continuousAt.preimage_mem_nhds hp
  filter_upwards [hmem] with y hy
  let f (e : (𝓞 K)ˣ) (t : ℝ) :=
    CompactFourier.wave τ⁻¹ (v e y.2) * sliceValue W t (v e y.2)
  have heq : (fun t => radialProfile τ W hW t (q y.2)) = fun t => ∑ e ∈ E, f e t :=
    funext fun t => hE τ t y.2 hy
  change iteratedDeriv n (fun t => radialProfile τ W hW t (q y.2)) y.1 = _
  have hf (e : (𝓞 K)ˣ) (_ : e ∈ E) : ContDiffAt ℝ n (f e) y.1 :=
    (contDiff_const.mul ((sliceValue_smooth W hw hr hs (v e y.2)).of_le
      (WithTop.coe_le_coe.mpr (ENat.natCast_lt_top n).le))).contDiffAt
  rw [heq,iteratedDeriv_fun_sum hf]
  apply Finset.sum_congr rfl
  intro e _
  exact iteratedDeriv_const_mul_field (n := n) (x := y.1)
    (CompactFourier.wave τ⁻¹ (v e y.2)) (fun t => sliceValue W t (v e y.2))

theorem profile_smooth (τ : ↥(normOne K) →ₜ* Circle)
    (W : C(V, ℂ)) (hW : HasCompactSupport W) (hw : ContDiff ℝ ∞ W)
    {r : ℝ} (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → r ≤ mixedEmbedding.norm z) :
    ContDiff ℝ ∞ (radialProfile τ W hW) := by
  let g (n : ℕ) (t : ℝ) : C(AngQuot K, ℂ) :=
    ⟨fun z => iteratedDeriv n (fun x => radialProfile τ W hW x z) t,
      (profile_deriv_continuous τ W hW hw hr hs n).comp
        ((continuous_const (y := t)).prodMk continuous_id)⟩
  have hg : g 0 = radialProfile τ W hW := by
    funext t
    apply ContinuousMap.ext
    intro z
    exact congrFun (iteratedDeriv_zero (f := fun x => radialProfile τ W hW x z)) t
  rw [← hg]
  refine compactCurve_smooth g (profile_deriv_continuous τ W hW hw hr hs) ?_
  intro k t z
  change HasDerivAt (iteratedDeriv k (fun x => radialProfile τ W hW x z))
    (iteratedDeriv (k + 1) (fun x => radialProfile τ W hW x z) t) t
  rw [iteratedDeriv_succ]
  exact ((profile_pointwise τ W hW hw hr hs z).differentiable_iteratedDeriv k
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) t).hasDerivAt

end SarnakK.Hecke
