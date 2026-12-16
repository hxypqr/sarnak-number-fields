module

public import SarnakK.KaiKZeta

/-!
# Pure half-plane nonvanishing versus the bundled analytic hypothesis
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Complex Set Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- Pure nonvanishing of the analytic continuation of each unitary
Hecke series at regular points of the open half-plane. The germ
at 2 is specified using the original Dirichlet series. The assertion
neither supplies a continuation nor requests an estimate on one. -/
def ZeroFreeGerms (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (χ : HeckeCharacter K) (f : ℂ → ℂ) (U : Set ℂ),
    IsOpen U → IsPreconnected U → (2:ℂ) ∈ U → AnalyticOnNhd ℂ f U →
    (∀ᶠ z in 𝓝 (2:ℂ), HasSum (idealTerm χ z) (f z)) →
    ∀ z ∈ U, 7/8 < z.re → f z ≠ 0

private theorem germ_right : ∀ᶠ z in 𝓝 (2:ℂ), 1 < z.re :=
  (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (2:ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)

/-- Comparing germs after clearing the possible pole avoids assuming
that the candidate continuation and the regularization have the same domain. -/
theorem Hypothesis.zeroFree (h : Hypothesis K) : ZeroFreeGerms K := by
  intro χ f U _ hU h₂ hf hs
  obtain ⟨D⟩ := regularize h χ
  have ha : AnalyticOnNhd ℂ D.F U := fun z _ => D.entire.analyticAt z
  have hb : Differentiable ℂ (poleFactor D.pole) := by
    cases D.pole with
    | none => exact differentiable_const _
    | some p => exact differentiable_id.sub_const p
  have hg : AnalyticOnNhd ℂ (fun z => f z * poleFactor D.pole z) U :=
    fun z hz => (hf _ hz).mul (hb.analyticAt z)
  have he : D.F =ᶠ[𝓝 (2:ℂ)] (fun z => f z * poleFactor D.pole z) := by
    filter_upwards [germ_right,hs] with z hz hsum
    rw [D.normalized _ hz,(D.series z hz).unique hsum]
  intro z hz hz' hzero
  apply D.free z hz'
  rw [ha.eqOn_of_preconnected_of_eventuallyEq hg hU h₂ he hz]
  dsimp only
  rw [hzero,zero_mul]

/-- Shift one scalar numerator to every norm character. The pole at
1+it has the actual positive Dedekind residue, by a one-sided limit. -/
theorem ZetaNumerator.norm_branch {Z : ℂ → ℂ} (h : ZetaNumerator K Z)
    {χ : HeckeCharacter K} {t : ℝ} (ht : IdelicPower χ t) :
    ∃ (p : ℂ) (F : ℂ → ℂ), p.re = 1 ∧ Differentiable ℂ F ∧ F p ≠ 0 ∧
      ∀ s : ℂ, 1 < s.re → HasSum (idealTerm χ s) (F s / (s-p)) := by
  let a := (t:ℂ)*I
  refine ⟨1+a,fun s => Z (s-a),by simp [a],h.1.comp (differentiable_id.sub_const _),?_,?_⟩
  · dsimp only
    rw [add_sub_cancel_right,h.value_one]
    exact ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)
  intro s hs
  have hsa : 1 < (s-a).re := by simpa [a] using hs
  have hn : s-a-1 ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne Complex.re
    (by rw [one_re]; exact hsa.ne'))
  dsimp only
  rw [h.2 _ hsa,add_comm (1:ℂ),← sub_sub,mul_div_cancel_left₀ _ hn]
  exact ht.series_zeta s hs

theorem ZeroFreeGerms.hypothesis (h : ZeroFreeGerms K)
    (hn : NonNormContinuation K) {Z : ℂ → ℂ} (hz : ZetaNumerator K Z) :
    Hypothesis K := by
  intro χ
  by_cases hχ : ∃ t : ℝ, IdelicPower χ t
  · obtain ⟨t,ht⟩ := hχ
    obtain ⟨p,F,hp,hd,hF,hs⟩ := hz.norm_branch ht
    let f := fun s => F s / (s-p)
    have hf : DifferentiableOn ℂ f ({p} : Set ℂ)ᶜ :=
      hd.differentiableOn.div (differentiable_id.sub_const p).differentiableOn
        (fun _ h => sub_ne_zero.mpr h)
    refine ⟨f,{p},Set.subsingleton_singleton,hf,?_,hs,?_⟩
    · intro z hz
      obtain rfl : z = p := hz
      exact ⟨hp,F,hd.analyticAt _,hF,Eventually.of_forall (fun _ => rfl)⟩
    have h₂ : (2:ℂ) ∈ ({p} : Set ℂ)ᶜ := by
      apply ne_of_apply_ne Complex.re
      rw [hp]
      norm_num
    have hu := (isPathConnected_compl_singleton_of_one_lt_rank
      (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; norm_num) p).isConnected.isPreconnected
    intro s hS hs'
    exact h χ f _ isOpen_compl_singleton hu h₂
      (hf.analyticOnNhd isOpen_compl_singleton) (germ_right.mono hs) s hs' hS
  obtain ⟨f,hd,hs⟩ := hn χ (not_exists.mp hχ)
  refine ⟨f,∅,Set.subsingleton_empty,hd.differentiableOn,by simp,hs,?_⟩
  intro s hS _
  exact h χ f Set.univ isOpen_univ isPreconnected_univ (Set.mem_univ _)
    (fun z _ => hd.analyticAt z) (germ_right.mono hs) s (Set.mem_univ _) hS

/-- Once the classical completed functions have been supplied, the only
content of the bundled hypothesis is nonvanishing at regular points. -/
theorem hypothesis_iff_zeroFree (hc : CompletedHecke K) (hz : ZetaCompletion K) :
    Hypothesis K ↔ ZeroFreeGerms K := by
  obtain ⟨_,h⟩ := hz.numerator
  exact ⟨Hypothesis.zeroFree,fun hf =>
    hf.hypothesis hc.unconditional_equation.continuation h⟩

end SarnakK.Hecke
