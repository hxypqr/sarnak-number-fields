module

public import SarnakK.ProfileSmooth

/-!
# Radial differentiation of periodized weights

On the norm-one group, the slice with parameter t evaluates the
original weight at t^(1/[K:ℚ]) times the argument. Thus the operator
t d/dt acts on the mixed-space weight by its Euler derivative divided
by the degree. Derivatives preserve the closed support annulus, and
the same differentiated weight works for every twist.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Set Filter Topology
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

private theorem slice_hasDerivAt (W W' : C(V, ℂ)) (hw : ContDiff ℝ ∞ W)
    (he : ∀ z, W' z = (Module.finrank ℚ K : ℝ)⁻¹ • (fderiv ℝ W z) z)
    {t : ℝ} (ht : 0 < t) (u : ↥(normOne K)) :
    HasDerivAt (fun s => radialSlice W s u) (t⁻¹ • radialSlice W' t u) t := by
  let a := (Module.finrank ℚ K : ℝ)⁻¹
  let v := u.val.val
  have hd := (Real.hasDerivAt_rpow_const (p := a) (Or.inl ht.ne')).smul_const v
  have hf := ((hw.differentiable (by simp)) (t ^ a • v)).hasFDerivAt.comp_hasDerivAt t hd
  have ha : t⁻¹ * a * t ^ a = a * t ^ (a - 1) := by
    rw [Real.rpow_sub_one ht.ne']
    ring
  have hv : t⁻¹ • W' (t ^ a • v) =
      (fderiv ℝ W (t ^ a • v)) ((a * t ^ (a - 1)) • v) := by
    rw [he, map_smul, map_smul, smul_smul, smul_smul]
    change (t⁻¹ * a * t ^ a) • (fderiv ℝ W (t ^ a • v)) v = _
    rw [ha]
  change HasDerivAt (fun s : ℝ => W (s ^ a • v)) (t⁻¹ • W' (t ^ a • v)) t
  rw [hv]
  exact hf

private theorem profile_sum (τ : ↥(normOne K) →ₜ* Circle)
    (W : C(V, ℂ)) (hW : HasCompactSupport W) {r : ℝ} (hr : 0 < r)
    (hs : ∀ z, W z ≠ 0 → r ≤ mixedEmbedding.norm z) (u : ↥(normOne K)) :
    ∃ E : Finset (𝓞 K)ˣ, ∀ S : Finset (𝓞 K)ˣ, E ⊆ S → ∀ t : ℝ, 0 < t →
      radialProfile τ W hW t (QuotientGroup.mk u) =
        ∑ e ∈ S, CompactFourier.wave τ⁻¹ (u * normUnits K e) *
          radialSlice W t (u * normUnits K e) := by
  obtain ⟨E,hE⟩ := radialSlice_window W hW hr hs
    (show IsCompact ({u} : Set ↥(normOne K)) from isCompact_singleton)
  refine ⟨E, fun S hS t ht => ?_⟩
  rw [radialProfile,dite_eq_left ht]
  change (∑' e : (𝓞 K)ˣ, CompactFourier.wave τ⁻¹ (u * normUnits K e) *
    radialSlice W t (u * normUnits K e)) = _
  apply tsum_eq_sum
  intro e he
  rw [hE t ht u rfl e (fun h => he (hS h)),mul_zero]

theorem profile_radial_eq (τ : ↥(normOne K) →ₜ* Circle)
    (W W' : C(V, ℂ)) (hW : HasCompactSupport W) (hW' : HasCompactSupport W')
    (hw : ContDiff ℝ ∞ W)
    (he : ∀ z, W' z = (Module.finrank ℚ K : ℝ)⁻¹ • (fderiv ℝ W z) z)
    {r : ℝ} (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → r ≤ mixedEmbedding.norm z)
    (hs' : ∀ z, W' z ≠ 0 → r ≤ mixedEmbedding.norm z) :
    CompactFourier.radialMap (radialProfile τ W hW) = radialProfile τ W' hW' := by
  funext t
  by_cases ht : 0 < t
  · apply ContinuousMap.ext
    intro z
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (normUnits K).range z
    let q : AngQuot K := QuotientGroup.mk u
    let ev : C(AngQuot K, ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ q
    have hp := profile_smooth τ W hW hw hr hs
    have hder : deriv (fun s => radialProfile τ W hW s q) t =
        (deriv (radialProfile τ W hW) t) q :=
      (ev.hasFDerivAt.comp_hasDerivAt t
        ((contDiff_infty_iff_deriv.mp hp).1 t).hasDerivAt).deriv
    obtain ⟨E,hE⟩ := profile_sum τ W hW hr hs u
    obtain ⟨E',hE'⟩ := profile_sum τ W' hW' hr hs' u
    let S := E ∪ E'
    let v (e : (𝓞 K)ˣ) := u * normUnits K e
    let c (e : (𝓞 K)ˣ) := CompactFourier.wave τ⁻¹ (v e)
    let f (e : (𝓞 K)ˣ) (s : ℝ) := c e * radialSlice W s (v e)
    let g (e : (𝓞 K)ˣ) := c e * (t⁻¹ • radialSlice W' t (v e))
    have hd : HasDerivAt (fun s => ∑ e ∈ S, f e s) (∑ e ∈ S, g e) t :=
      HasDerivAt.fun_sum (A := f) (A' := g) (u := S)
        (fun e _ => (slice_hasDerivAt W W' hw he ht (v e)).const_mul (c e))
    have hsum : (fun s => radialProfile τ W hW s q) =ᶠ[𝓝 t]
        (fun s => ∑ e ∈ S, f e s) := by
      filter_upwards [lt_mem_nhds ht] with s hspos
      exact hE S Finset.subset_union_left s hspos
    have hu : radialProfile τ W' hW' t q = ∑ e ∈ S, c e * radialSlice W' t (v e) :=
      hE' S Finset.subset_union_right t ht
    change t • (deriv (radialProfile τ W hW) t) q = radialProfile τ W' hW' t q
    rw [← hder,(hd.congr_of_eventuallyEq hsum).deriv,hu,Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    change t • (c e * (t⁻¹ • radialSlice W' t (v e))) = c e * radialSlice W' t (v e)
    rw [mul_smul_comm (t⁻¹), smul_inv_smul₀ ht.ne']
  · have hlt := (le_of_not_gt ht).trans_lt hr
    have hz : radialProfile τ W hW =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [gt_mem_nhds hlt] with s hst
      exact radialProfile_zero_of_lt W hW hs τ hst
    rw [CompactFourier.radialMap, hz.deriv_eq, radialProfile_zero_of_lt W' hW' hs' τ hlt]
    simp

theorem profile_radial (W : C(V, ℂ)) (hW : HasCompactSupport W) (hw : ContDiff ℝ ∞ W)
    {r R : ℝ} (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R) :
    ∃ W' : C(V, ℂ), ∃ hW' : HasCompactSupport W', ContDiff ℝ ∞ W' ∧
      (∀ z, W' z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R) ∧
      ∀ τ, CompactFourier.radialMap (radialProfile τ W hW) = radialProfile τ W' hW' := by
  let a := (Module.finrank ℚ K : ℝ)⁻¹
  have hf : ContDiff ℝ ∞ (fderiv ℝ W) := hw.fderiv_right (by simp)
  have hd : ContDiff ℝ ∞ (fun z => a • (fderiv ℝ W z) z) :=
    (contDiff_const (c := a)).smul (hf.clm_apply contDiff_id)
  let W' : C(V, ℂ) := ⟨fun z => a • (fderiv ℝ W z) z,hd.continuous⟩
  have he (z : V) : W' z = a • (fderiv ℝ W z) z := rfl
  have hsub : Function.support W' ⊆ tsupport W := by
    intro z hz
    by_contra hn
    apply hz
    rw [he,fderiv_of_notMem_tsupport ℝ hn]
    change a • (0 : ℂ) = 0
    exact smul_zero _ _
  have hW' : HasCompactSupport W' := hW.mono' hsub
  have hc : tsupport W ⊆ {z : V | mixedEmbedding.norm z ∈ Icc r R} :=
    closure_minimal (fun z hz => hs z hz)
      (isClosed_Icc.preimage (mixedEmbedding.continuous_norm K))
  have hs' (z : V) (hz : W' z ≠ 0) : mixedEmbedding.norm z ∈ Icc r R := hc (hsub hz)
  exact ⟨W',hW',hd,hs',fun τ => profile_radial_eq τ W W' hW hW' hw he hr
    (fun z hz => (hs z hz).1) (fun z hz => (hs' z hz).1)⟩

theorem profile_radial_iterate (W : C(V, ℂ)) (hW : HasCompactSupport W)
    (hw : ContDiff ℝ ∞ W) {r R : ℝ} (hr : 0 < r)
    (hs : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R) (k : ℕ) :
    ∃ W' : C(V, ℂ), ∃ hW' : HasCompactSupport W', ContDiff ℝ ∞ W' ∧
      (∀ z, W' z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R) ∧
      ∀ τ, CompactFourier.radialMap^[k] (radialProfile τ W hW) = radialProfile τ W' hW' := by
  induction k with
  | zero => exact ⟨W,hW,hw,hs,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨W₁,hW₁,hw₁,hs₁,h₁⟩ := ih
    obtain ⟨W₂,hW₂,hw₂,hs₂,h₂⟩ := profile_radial W₁ hW₁ hw₁ hr hs₁
    refine ⟨W₂,hW₂,hw₂,hs₂,fun τ => ?_⟩
    rw [Function.iterate_succ_apply', h₁ τ, h₂ τ]

end SarnakK.Hecke
