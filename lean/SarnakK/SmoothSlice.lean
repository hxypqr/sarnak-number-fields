module

public import SarnakK.RadialSupport

/-!
# Smooth radial slices and their derivatives

Extend the slice by zero at nonpositive radii. At radius zero the
mixed norm of the dilated vector tends to zero locally in both
variables, so the lower support cutoff makes the extension locally
constant. The partial derivatives in the first variable are smooth
on the ambient product before restriction to the norm-one group.
-/

@[expose] public section
noncomputable section
open scoped Classical ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Topology Filter

private theorem smooth_partials {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × E → ℂ} (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × E => iteratedDeriv n (fun t => g (t,p.2)) p.1) := by
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact hg
  | succ n ih =>
    let F (p : ℝ × E) (t : ℝ) := iteratedDeriv n (fun s => g (s,p.2)) t
    have hc : ContDiff ℝ ∞ (fun q : (ℝ × E) × ℝ => (q.2,q.1.2)) :=
      contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)
    have hf : ContDiff ℝ ∞ (Function.uncurry F) := ih.comp hc
    have hd : ContDiff ℝ ∞ (fun p : ℝ × E => fderiv ℝ (F p) p.1) :=
      ContDiff.fderiv (f := F) (g := Prod.fst) hf contDiff_fst (by simp)
    simp only [iteratedDeriv_succ]
    exact hd.clm_apply (contDiff_const (c := (1 : ℝ)))

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

private def sliceKernel (W : C(V, ℂ)) (p : ℝ × V) : ℂ :=
  if 0 < p.1 then W (p.1 ^ (Module.finrank ℚ K : ℝ)⁻¹ • p.2) else 0

private theorem sliceKernel_smooth (W : C(V, ℂ)) (hW : ContDiff ℝ ∞ W)
    {r : ℝ} (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → r ≤ mixedEmbedding.norm z) :
    ContDiff ℝ ∞ (sliceKernel W) := by
  let a := (Module.finrank ℚ K : ℝ)⁻¹
  have ha : 0 < a := inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  let F (p : ℝ × V) := p.1 ^ a • p.2
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have ht : ContinuousAt (fun y : ℝ × V => y.1) p := continuous_fst.continuousAt
  rcases lt_trichotomy p.1 0 with hp | hp | hp
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [ht.eventually (gt_mem_nhds hp)] with y hy
    rw [sliceKernel, ite_eq_right (not_lt_of_ge (show y.1 < 0 from hy).le)]
  · have hc : Continuous F := by
      have ht' : Continuous (fun y : ℝ × V => y.1 ^ a) :=
        continuous_fst.rpow_const (fun _ => Or.inr ha.le)
      exact ht'.smul continuous_snd
    have hn : Continuous (fun y => mixedEmbedding.norm (F y)) :=
      (mixedEmbedding.continuous_norm K).comp hc
    have hp' : mixedEmbedding.norm (F p) < r := by
      unfold F
      rw [hp, Real.zero_rpow ha.ne', zero_smul, map_zero]
      exact hr
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hn.continuousAt.eventually (gt_mem_nhds hp')] with y hy
    change (if 0 < y.1 then W (F y) else 0) = 0
    split
    · by_contra h
      exact (not_lt_of_ge (hs _ h)) hy
    · rfl
  · have hpow : ContDiffAt ℝ ∞ (fun y : ℝ × V => y.1 ^ a) p :=
      contDiffAt_fst.rpow_const_of_ne hp.ne'
    have hF : ContDiffAt ℝ ∞ F p := hpow.smul contDiffAt_snd
    apply (hW.comp_contDiffAt p hF).congr_of_eventuallyEq
    filter_upwards [ht.eventually (lt_mem_nhds hp)] with y hy
    change (if 0 < y.1 then W (F y) else 0) = W (F y)
    exact ite_eq_left (show 0 < y.1 from hy)

def sliceValue (W : C(V, ℂ)) (t : ℝ) (u : ↥(normOne K)) : ℂ :=
  if 0 < t then radialSlice W t u else 0

theorem sliceValue_smooth (W : C(V, ℂ)) (hW : ContDiff ℝ ∞ W)
    {r : ℝ} (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → r ≤ mixedEmbedding.norm z)
    (u : ↥(normOne K)) : ContDiff ℝ ∞ (fun t => sliceValue W t u) := by
  have hu : ContDiff ℝ ∞ (fun t : ℝ => (t,u.val.val)) :=
    contDiff_id.prodMk contDiff_const
  exact (sliceKernel_smooth W hW hr hs).comp hu

theorem sliceValue_continuous (W : C(V, ℂ)) (hW : ContDiff ℝ ∞ W)
    {r : ℝ} (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → r ≤ mixedEmbedding.norm z) (n : ℕ) :
    Continuous (fun p : ℝ × ↥(normOne K) => iteratedDeriv n (fun t => sliceValue W t p.2) p.1) := by
  have hu : Continuous (fun p : ℝ × ↥(normOne K) => (p.1,p.2.val.val)) :=
    continuous_fst.prodMk ((normOne_closedEmbedding K).continuous.comp continuous_snd)
  exact (smooth_partials (sliceKernel_smooth W hW hr hs) n).continuous.comp hu

end SarnakK.Hecke
