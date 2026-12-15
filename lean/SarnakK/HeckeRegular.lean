module

public import SarnakK.Hecke

/-!
# Removing the possible simple pole before shifting a contour

The possible polar summand of the negative logarithmic derivative
has coefficient one. The other term is holomorphic throughout the
open zero-free half-plane. The original Dirichlet series is kept
in the conclusion.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Filter Topology NumberField
open scoped Classical

abbrev sigma₀ : ℝ := 7 / 8 + 1 / 100

def polar : Option ℂ → ℂ → ℂ
  | none, _ => 0
  | some p, s => (s - p)⁻¹

def poleFactor : Option ℂ → ℂ → ℂ
  | none, _ => 1
  | some p, s => s - p

structure Regularized {K : Type} [Field K] [NumberField K] (χ : HeckeCharacter K) where
  f : ℂ → ℂ
  pole : Option ℂ
  F : ℂ → ℂ
  pole_re : ∀ p, pole = some p → p.re = 1
  series : ∀ s : ℂ, 1 < s.re →
    HasSum (fun I : Ideal (𝓞 K) => coeff χ I * (Ideal.absNorm I : ℂ) ^ (-s)) (f s)
  nonzero : ∀ s : ℂ, 1 < s.re → f s ≠ 0
  diff : ∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ f s
  normalized : ∀ s : ℂ, 1 < s.re → F s = f s * poleFactor pole s
  entire : Differentiable ℂ F
  free : ∀ s : ℂ, 7 / 8 < s.re → F s ≠ 0
  split : ∀ s : ℂ, 7 / 8 < s.re → pole ≠ some s →
    -logDeriv f s = polar pole s - logDeriv F s

variable {K : Type} [Field K] [NumberField K]

theorem regularize (h : Hypothesis K) (χ : HeckeCharacter K) :
    Nonempty (Regularized χ) := by
  obtain ⟨f,P,hP,hf,hpole,hseries,hfree⟩ := h χ
  have hd (s : ℂ) (hs : s ∉ P) : DifferentiableAt ℂ f s :=
    hf.differentiableAt (hP.finite.isClosed.isOpen_compl.mem_nhds hs)
  have hn (s : ℂ) (hs : 1 < s.re) : f s ≠ 0 :=
    hfree s (by linarith) (fun ht => hs.ne (hpole s ht).1.symm)
  have hdiff (s : ℂ) (hs : 1 < s.re) : DifferentiableAt ℂ f s :=
    hd s (fun ht => hs.ne (hpole s ht).1.symm)
  rcases P.eq_empty_or_nonempty with he | ⟨p,hp⟩
  · subst P
    exact ⟨⟨f,none,f,by simp,hseries,hn,hdiff,by simp [poleFactor],
      fun s => hd s (by simp),
      fun s hs => hfree s hs (by simp),fun s _ _ => by simp [polar]⟩⟩
  obtain ⟨hp₁,g,hg,hg₀,he⟩ := hpole p hp
  let L : ℂ → ℂ := fun z => z - p
  let F : ℂ → ℂ := fun z => if z = p then g p else f z * L z
  have hne (s : ℂ) (hs : s ≠ p) : s ∉ P := fun h' => hs (hP h' hp)
  have heq (s : ℂ) (hs : s ≠ p) : F =ᶠ[𝓝 s] f * L := by
    have hn : ∀ᶠ z in 𝓝 s, z ≠ p := (isOpen_compl_singleton.mem_nhds (show s ∈ ({p} : Set ℂ)ᶜ from hs))
    filter_upwards [hn] with z hz
    change (if z = p then g p else f z * L z) = f z * L z
    exact ite_eq_right hz
  have hnorm (s : ℂ) (hs : 1 < s.re) : F s = f s * poleFactor (some p) s := by
    have hsp : s ≠ p := by intro he'; subst s; linarith
    exact (heq s hsp).eq_of_nhds
  refine ⟨⟨f,some p,F,?_,hseries,hn,hdiff,hnorm,?_,?_,?_⟩⟩
  · intro q hq
    cases hq
    exact hp₁
  · intro s
    by_cases hs : s = p
    · subst s
      have he' : ∀ᶠ z in 𝓝 p, z ≠ p → f z = g z / (z - p) :=
        eventually_nhdsWithin_iff.mp he
      have hfg : F =ᶠ[𝓝 p] g := by
        filter_upwards [he'] with z hz
        by_cases hzp : z = p
        · subst z
          simp [F]
        · simp only [F, L, ite_eq_right hzp, hz hzp, div_mul_cancel₀ _ (sub_ne_zero.mpr hzp)]
      exact hg.differentiableAt.congr_of_eventuallyEq hfg
    · exact ((hd s (hne s hs)).mul
        (show DifferentiableAt ℂ L s from ((hasDerivAt_id' s).sub_const p).differentiableAt)).congr_of_eventuallyEq
          (heq s hs)
  · intro s hs
    by_cases hsp : s = p
    · subst s
      simpa [F] using hg₀
    · rw [(heq s hsp).eq_of_nhds, Pi.mul_apply]
      exact mul_ne_zero (hfree s hs (hne s hsp)) (sub_ne_zero.mpr hsp)
  · intro s hs hn
    have hsp : s ≠ p := fun h' => hn (congrArg some h'.symm)
    have hL : HasDerivAt L 1 s := (hasDerivAt_id' s).sub_const p
    have hlog : logDeriv L s = (s - p)⁻¹ := by
      rw [logDeriv_apply, hL.deriv, one_div]
    rw [(logDeriv_congr_nhds (heq s hsp)).eq_of_nhds, logDeriv_mul s
      (hfree s hs (hne s hsp)) (show L s ≠ 0 from sub_ne_zero.mpr hsp)
      (hd s (hne s hsp)) hL.differentiableAt, hlog, polar]
    abel

variable {χ : HeckeCharacter K}

theorem Regularized.analytic_log (D : Regularized χ) (s : ℂ) (hs : 7 / 8 < s.re) :
    AnalyticAt ℂ (logDeriv D.F) s := by
  have h := D.entire.analyticAt s
  exact h.deriv.div h (D.free _ hs)

theorem Regularized.zero_gap (D : Regularized χ) {s ρ : ℂ}
    (hs : 7 / 8 + 1 / 100 ≤ s.re) (hz : D.F ρ = 0) :
    1 / 100 ≤ ‖s - ρ‖ := by
  have hρ : ρ.re ≤ 7 / 8 := le_of_not_gt (fun h => D.free _ h hz)
  refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm (s - ρ)))
  rw [Complex.sub_re]
  linarith

theorem Regularized.zero_sum (D : Regularized χ) {s : ℂ}
    (hs : 7 / 8 + 1 / 100 ≤ s.re) (Z : Multiset ℂ) (hz : ∀ ρ ∈ Z, D.F ρ = 0) :
    ‖(Z.map (fun ρ => (s - ρ)⁻¹)).sum‖ ≤ 100 * Z.card := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | @cons a Z ih =>
    have hg := D.zero_gap hs (hz a (Multiset.mem_cons.mpr (.inl rfl)))
    have h1 : ‖(s - a)⁻¹‖ ≤ 100 := by
      rw [norm_inv]
      rw [← one_div, div_le_iff₀ (by linarith : 0 < ‖s - a‖)]
      linarith
    have h2 := ih (fun z h => hz z (Multiset.mem_cons.mpr (.inr h)))
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end SarnakK.Hecke
