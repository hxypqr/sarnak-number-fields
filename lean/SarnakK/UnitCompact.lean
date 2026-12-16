module

public import SarnakK.UnitTwist

/-!
# A compact parameter space for extensions of integral unit characters

One finite set of powers of a fixed coordinate phase accounts for torsion.
The arguments on a system of fundamental units vary over a closed cube.
Joint continuity is only required of the parametrization, so choosing a
principal argument to prove surjectivity causes no discontinuity problem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField NumberField.mixedEmbedding
open NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

abbrev UnitArguments (K : Type) [Field K] [NumberField K] :=
  Fin (NumberField.Units.rank K) → ↥(Set.Icc (-Real.pi) Real.pi)

abbrev UnitParameter (K : Type) [Field K] [NumberField K] (N : ℕ) :=
  Fin N × UnitArguments K

theorem torsion_family (K : Type) [Field K] [NumberField K] :
    ∃ (N : ℕ) (τ : Fin N → ↥(normOne K) →ₜ* Circle), ∀ ρ : (𝓞 K)ˣ →* Circle,
      ∃ i, ∀ e : (𝓞 K)ˣ, e ∈ torsion K → τ i (normUnits K e) = ρ e := by
  obtain ⟨p,hp⟩ := complex_coordinate K
  obtain ⟨χ,hχ⟩ := coordinate_phase p hp
  let φ := p.comp (mixedEmbedding K)
  obtain ⟨g,hg⟩ := exists_zpow_surjective ↥(torsion K)
  let a := g.val
  have ha : IsOfFinOrder a := g.property
  letI : NeZero (orderOf a) := ⟨(orderOf_pos_iff.mpr ha).ne'⟩
  have hroot : IsPrimitiveRoot (φ (a : K)) (orderOf a) :=
    (IsPrimitiveRoot.coe_coe_iff.mpr (IsPrimitiveRoot.orderOf a)).map_of_injective φ.injective
  have hphase : (χ (normUnits K a) : ℂ) = φ (a : K) := by
    rw [hχ]
    change φ (a : K) / (‖φ (a : K)‖ : ℂ) = φ (a : K)
    rw [(hroot.isOfFinOrder (NeZero.ne _)).norm_eq_one, Complex.ofReal_one, div_one]
  refine ⟨orderOf a, fun i => χ ^ i.val, ?_⟩
  intro ρ
  have hr : (ρ a : ℂ) ^ orderOf a = 1 := by
    rw [← Circle.coe_pow, ← map_pow, pow_orderOf_eq_one, map_one, Circle.coe_one]
  obtain ⟨n,hn,heq⟩ := hroot.eq_pow_of_pow_eq_one hr
  have hgen : (χ ^ n) (normUnits K a) = ρ a := by
    apply Circle.ext
    rw [ContinuousMonoidHom.pow_apply, Circle.coe_pow, hphase, heq]
  refine ⟨⟨n,hn⟩,?_⟩
  intro e he
  obtain ⟨m,hm⟩ := hg ⟨e,he⟩
  have hm' : a ^ m = e := by
    have h : ((g ^ m : torsion K) : (𝓞 K)ˣ) = e := congrArg Subtype.val hm
    rw [Subgroup.coe_zpow] at h
    exact h
  change (χ ^ n) (normUnits K e) = ρ e
  rw [← hm', map_zpow, map_zpow, hgen, map_zpow]

def unitLogForm (a : UnitArguments K) : logSpace K →ₗ[ℝ] ℝ :=
  ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)).constr ℝ (fun i => (a i).val)

theorem interpolate_units_bounded (ρ : (𝓞 K)ˣ →* Circle)
    (ht : ∀ e : (𝓞 K)ˣ, e ∈ torsion K → ρ e = 1) :
    ∃ a : UnitArguments K, ∀ e : (𝓞 K)ˣ,
      logTwist (unitLogForm (K := K) a) (normUnits K e) = ρ e := by
  let B := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  let a : UnitArguments K := fun i => ⟨(ρ (fundSystem K i) : ℂ).arg,
    (Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  let L := unitLogForm (K := K) a
  let ψ := (logTwist L).toMonoidHom.comp (normUnits K)
  have he (e : (𝓞 K)ˣ) : ψ e = Circle.exp (L (logEmbedding K (Additive.ofMul e))) := by
    change Circle.exp (L (logMap (mixedEmbedding K (e : K)))) = _
    rw [logMap_eq_logEmbedding e]
  have hz (e : (𝓞 K)ˣ) (h : e ∈ torsion K) : ψ e = ρ e := by
    rw [he, logEmbedding_eq_zero_iff.mpr h, map_zero, Circle.exp_zero, ht e h]
  have hf (i : Fin (NumberField.Units.rank K)) : ψ (fundSystem K i) = ρ (fundSystem K i) := by
    have hb : B i = logEmbedding K (Additive.ofMul (fundSystem K i)) := by
      rw [logEmbedding_fundSystem]
      exact (basisUnitLattice K).ofZLatticeBasis_apply ℝ (unitLattice K) i
    rw [he, ← hb]
    change Circle.exp (B.constr ℝ (fun j => (a j).val) (B i)) = _
    rw [B.constr_basis]
    exact Circle.exp_arg (ρ (fundSystem K i))
  refine ⟨a, fun e => ?_⟩
  change ψ e = ρ e
  obtain ⟨c,hc,_⟩ := exist_unique_eq_mul_prod K e
  rw [hc, map_mul, map_mul, hz c.1 c.1.property, map_prod, map_prod]
  simp only [map_zpow, hf]

private theorem continuous_log_family (K : Type) [Field K] [NumberField K] (N : ℕ) :
    Continuous (fun z : UnitParameter K N × ↥(normOne K) =>
      logTwist (unitLogForm (K := K) z.1.2) z.2) := by
  let B := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  have hx : Continuous (fun z : UnitParameter K N × ↥(normOne K) =>
      B.equivFun (logMap z.2.val.val)) :=
    B.equivFun.toLinearMap.continuous_of_finiteDimensional.comp
      ((normOne_log_continuous K).comp continuous_snd)
  have ha (i : Fin (NumberField.Units.rank K)) :
      Continuous (fun z : UnitParameter K N × ↥(normOne K) => (z.1.2 i).val) :=
    continuous_subtype_val.comp ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
  have hl : Continuous (fun z : UnitParameter K N × ↥(normOne K) =>
      B.constr ℝ (fun i => (z.1.2 i).val) (logMap z.2.val.val)) := by
    simp_rw [Module.Basis.constr_apply_fintype]
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hx).smul (ha i)
  exact Circle.exp.continuous.comp hl

private theorem continuous_torsion_family {N : ℕ} (τ : Fin N → ↥(normOne K) →ₜ* Circle) :
    Continuous (fun z : UnitParameter K N × ↥(normOne K) => τ z.1.1 z.2) := by
  let g : Fin N → C(↥(normOne K), Circle) := fun i => ⟨τ i,(τ i).continuous⟩
  have hg : Continuous g := continuous_of_discreteTopology
  have hf : Continuous (fun z : UnitParameter K N × ↥(normOne K) => g z.1.1) :=
    hg.comp (continuous_fst.comp continuous_fst)
  exact continuous_eval.comp (hf.prodMk continuous_snd)

theorem unit_compact (K : Type) [Field K] [NumberField K] :
    ∃ (N : ℕ) (τ : UnitParameter K N → ↥(normOne K) →ₜ* Circle),
      Continuous (fun z : UnitParameter K N × ↥(normOne K) => τ z.1 z.2) ∧
      ∀ ρ : (𝓞 K)ˣ →* Circle, ∃ p, ∀ e, τ p (normUnits K e) = ρ e := by
  obtain ⟨N,χ,hχ⟩ := torsion_family K
  refine ⟨N,fun p => logTwist (unitLogForm (K := K) p.2) * χ p.1,
    (continuous_log_family K N).mul (continuous_torsion_family χ),?_⟩
  intro ρ
  obtain ⟨i,hi⟩ := hχ ρ
  let σ := ρ / ((χ i).toMonoidHom.comp (normUnits K))
  have ht (e : (𝓞 K)ˣ) (h : e ∈ torsion K) : σ e = 1 := by
    change ρ e / χ i (normUnits K e) = 1
    rw [hi e h, div_self']
  obtain ⟨a,ha⟩ := interpolate_units_bounded σ ht
  refine ⟨(i,a), fun e => ?_⟩
  change logTwist (unitLogForm (K := K) a) (normUnits K e) * χ i (normUnits K e) = ρ e
  rw [ha]
  exact div_mul_cancel (ρ e) (χ i (normUnits K e))

end SarnakK.Hecke
