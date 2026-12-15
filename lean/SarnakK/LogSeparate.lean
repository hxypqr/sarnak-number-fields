module

public import SarnakK.UnitTwist

/-!
# Separation by logarithmic characters

A nonintegral coordinate in a Dirichlet lattice basis gives a
character trivial on all integral units. In the kernel of the logarithm
the omitted place also has absolute value one, by the norm equation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped Classical

theorem log_separate (K : Type) [Field K] [NumberField K] (x : ↥(normOne K))
    (hx : ∀ e : (𝓞 K)ˣ, logMap x.val.val ≠ logMap (normUnits K e).val.val) :
    ∃ ψ : ↥(normOne K) →ₜ* Circle, (∀ e, ψ (normUnits K e) = 1) ∧ ψ x ≠ 1 := by
  let B := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  have hs : Submodule.span ℤ (Set.range B) = unitLattice K :=
    Module.Basis.ofZLatticeBasis_span ℝ (unitLattice K) (basisUnitLattice K)
  have hu (e : (𝓞 K)ˣ) :
      logMap (normUnits K e).val.val = logEmbedding K (Additive.ofMul e) :=
    logMap_eq_logEmbedding e
  have hne : logMap x.val.val ∉ Submodule.span ℤ (Set.range B) := by
    rw [hs]
    rintro ⟨u,_,he⟩
    apply hx u.toMul
    rw [hu]
    exact he.symm
  rw [B.mem_span_iff_repr_mem ℤ] at hne
  obtain ⟨i,hi⟩ := not_forall.mp hne
  let L : logSpace K →ₗ[ℝ] ℝ := (2 * Real.pi) • B.coord i
  have he (y : ↥(normOne K)) :
      logTwist L y = Circle.exp (2 * Real.pi * B.repr (logMap y.val.val) i) := rfl
  refine ⟨logTwist L, fun e => ?_, ?_⟩
  · have hm : logMap (normUnits K e).val.val ∈ Submodule.span ℤ (Set.range B) := by
      rw [hs, hu]
      exact ⟨Additive.ofMul e, Submodule.mem_top, rfl⟩
    obtain ⟨n,hn⟩ := (B.mem_span_iff_repr_mem ℤ _).mp hm i
    rw [he, ← hn]
    exact Circle.exp_two_pi_mul_int n
  · rw [he]
    intro h
    obtain ⟨n,hn⟩ := Circle.exp_eq_one.mp h
    rw [mul_comm (n : ℝ)] at hn
    exact hi ⟨n,(mul_left_cancel₀ (show (2 : ℝ) * Real.pi ≠ 0 by positivity) hn).symm⟩

theorem normAtPlace_of_log_zero {K : Type} [Field K] [NumberField K] (x : ↥(normOne K))
    (h : logMap x.val.val = 0) (w : InfinitePlace K) :
    normAtPlace w x.val.val = 1 := by
  have hn : mixedEmbedding.norm x.val.val = 1 := x.property
  have hne := mixedEmbedding.norm_ne_zero_iff.mp (ne_of_eq_of_ne hn one_ne_zero)
  have hz (v : InfinitePlace K) (hv : v ≠ w₀) :
      (mult v : ℝ) * Real.log (normAtPlace v x.val.val) = 0 := by
    have hv' := congrFun h ⟨v,hv⟩
    rw [logMap_apply_of_norm_eq_one hn, Pi.zero_apply] at hv'
    exact hv'
  have hm : (mult w : ℝ) * Real.log (normAtPlace w x.val.val) = 0 := by
    by_cases hw : w = w₀
    · have hs := congrArg Real.log hn
      rw [mixedEmbedding.norm_apply, Real.log_prod (fun v _ => pow_ne_zero _ (hne v)),
        Real.log_one] at hs
      simp only [Real.log_pow] at hs
      rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w)
        (fun v _ hv => hz v (by rwa [← hw]))] at hs
      exact hs
    · exact hz w hw
  have hl := (mul_eq_zero.mp hm).resolve_left mult_coe_ne_zero
  have hp : 0 < normAtPlace w x.val.val :=
    lt_of_le_of_ne (normAtPlace_nonneg _ _) (hne w).symm
  exact (Real.exp_log hp).symm.trans ((congrArg Real.exp hl).trans Real.exp_zero)

end SarnakK.Hecke
