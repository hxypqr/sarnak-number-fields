module

public import SarnakK.AnalyticKRight

/-! # Gluing the two completed functions on the critical strip -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Complex MeasureTheory Set Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {P : InfinityType K} {q : ℝ} {L R : ℂ → ℂ} {ε : ℂ}

/-- On the left half-plane the dual completed series has no Gamma poles. -/
def InfinityType.reflected (P : InfinityType K) (q : ℝ) (ε : ℂ) (R : ℂ → ℂ) (s : ℂ) :=
  P.dual.complete q R (1-s) / ε

theorem InfinityType.reflected_diff (P : InfinityType K) (hq : 0 < q)
    (ε : ℂ) (hd : Differentiable ℂ R) {s : ℂ} (hs : s.re < 1) :
    DifferentiableAt ℂ (P.reflected q ε R) s := by
  have h : 0 < (1-s).re := by rw [sub_re,one_re]; linarith
  exact ((P.dual.complete_diff hq hd h).comp s
    (differentiableAt_id.const_sub (1:ℂ))).div_const _

theorem InfinityType.agree (hq : 0 < q)
    (hd : Differentiable ℂ L) (hd' : Differentiable ℂ R)
    (he : ∀ s : ℂ, s.re < 0 → P.decomplete q (P.reflected q ε R) s = L s)
    {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) :
    P.complete q L s = P.reflected q ε R s := by
  let U := {z : ℂ | z.re < 1}
  have hu : IsOpen U := isOpen_lt continuous_re continuous_const
  have hr : DifferentiableOn ℂ (P.reflected q ε R) U :=
    fun z hz => (P.reflected_diff hq ε hd' hz).differentiableWithinAt
  have ha : AnalyticOnNhd ℂ (P.decomplete q (P.reflected q ε R)) U := by
    have h := P.decomplete_entire hq (differentiable_const (1:ℂ))
    have ht := h.differentiableOn.mul hr
    change DifferentiableOn ℂ (fun z => P.decomplete q (fun _ => 1) z *
      P.reflected q ε R z) U at ht
    simp only [InfinityType.decomplete, mul_one] at ht
    exact ht.analyticOnNhd hu
  have hb : AnalyticOnNhd ℂ L U := fun z _ => hd.analyticAt z
  have hn : P.decomplete q (P.reflected q ε R) =ᶠ[𝓝 (-1:ℂ)] L := by
    have h₀ : IsOpen {z : ℂ | z.re < 0} := isOpen_lt continuous_re continuous_const
    filter_upwards [h₀.mem_nhds (show (-1:ℂ).re < 0 by norm_num)] with z hz
    exact he z hz
  have h₁ := ha.eqOn_of_preconnected_of_eventuallyEq hb
    (convex_halfSpace_re_lt 1).isPreconnected (show (-1:ℂ).re < 1 by norm_num) hn hs'
  have h₂ : (q:ℂ)^(s/2) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hq.ne'))
  have h₃ := P.profile_ne_zero hs
  rw [InfinityType.complete,← h₁,InfinityType.decomplete]
  field_simp

def InfinityType.joined (P : InfinityType K) (q : ℝ) (ε : ℂ) (L R : ℂ → ℂ) (s : ℂ) :=
  if 1/2 ≤ s.re then P.complete q L s else P.reflected q ε R s

theorem InfinityType.joined_entire (hq : 0 < q)
    (hd : Differentiable ℂ L) (hd' : Differentiable ℂ R)
    (he : ∀ s : ℂ, s.re < 0 → P.decomplete q (P.reflected q ε R) s = L s) :
    Differentiable ℂ (P.joined q ε L R) := by
  intro s
  by_cases hs : 0 < s.re
  · refine (P.complete_diff hq hd hs).congr_of_eventuallyEq ?_
    have hu : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hu.mem_nhds hs] with z hz
    rw [InfinityType.joined]
    split
    · rfl
    next h => exact (InfinityType.agree hq hd hd' he hz (by linarith)).symm
  have hs' : s.re < 1 := by linarith
  refine (P.reflected_diff hq ε hd' hs').congr_of_eventuallyEq ?_
  have hu : IsOpen {s : ℂ | s.re < 1} := isOpen_lt continuous_re continuous_const
  filter_upwards [hu.mem_nhds hs'] with z hz
  rw [InfinityType.joined]
  split
  next h => exact InfinityType.agree hq hd hd' he (by linarith) hz
  rfl

theorem InfinityType.joined_strip (P : InfinityType K) (hq : 0 < q)
    (hε : ‖ε‖ = 1) (hg : QuadraticStrip L) (hg' : QuadraticStrip R) :
    QuadraticStrip (P.joined q ε L R) := by
  obtain ⟨A,B,hA,hB,h⟩ := P.complete_bound hq hg
  obtain ⟨C,D,hC,hD,k⟩ := P.dual.complete_bound hq hg'
  refine ⟨max A C,max B D,hA.trans (le_max_left _ _),hB.trans (le_max_left _ _),fun z hz => ?_⟩
  rw [InfinityType.joined]
  split
  next h₁ =>
    refine (h z h₁ hz.2).trans ?_
    exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))) (by positivity)
        (hA.trans (le_max_left _ _))
  next h₁ =>
    have hs : (1-z).re = 1-z.re := by rw [sub_re,one_re]
    rw [InfinityType.reflected,norm_div,hε,div_one]
    refine (k _ (by linarith) (by linarith [hz.1])).trans ?_
    rw [sub_im,one_im,zero_sub,abs_neg]
    exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))) (by positivity)
        (hC.trans (le_max_right _ _))

end SarnakK.Hecke
