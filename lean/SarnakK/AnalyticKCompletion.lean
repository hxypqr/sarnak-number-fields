module

public import SarnakK.AnalyticKOrder

/-! # Completed Hecke functions and the two polar factors -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex NumberField Set Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- A norm twist has one pole from the original series and one from the dual.
Both are removed in a completed function. -/
def completionPoles (ρ : Option ℝ) (s : ℂ) : ℂ :=
  match ρ with
  | none => 1
  | some t => (s - (1+(t:ℂ)*I)) * (s-(t:ℂ)*I)

theorem completionPoles_reflection (ρ : Option ℝ) (s : ℂ) :
    completionPoles (ρ.map Neg.neg) (1-s) = completionPoles ρ s := by
  cases ρ with
  | none => rfl
  | some t =>
    simp only [Option.map_some, completionPoles,ofReal_neg]
    ring

/-- The right half-plane expression is only used where the ideal sum
converges absolutely. -/
def completedSeries (χ : HeckeCharacter K) (P : InfinityType K)
    (q : ℝ) (ρ : Option ℝ) (s : ℂ) : ℂ :=
  (q:ℂ)^(s/2) * P.profile s * (∑' J, idealTerm χ s J) * completionPoles ρ s

/-- Classical unitary Hecke functional equation, with both sides specified
in their respective half-planes of absolute convergence. We ask only for
a nonuniform growth bound on one strip for the entire completed numerator. Our convention
for ε is the inverse of the root number multiplying the dual series.
The pole parameter is permitted only for a twist of the trivial character. -/
def CompletedHecke (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ χ : HeckeCharacter K,
    ∃ (P : InfinityType K) (f : Ideal (𝓞 K)) (ε : ℂ) (ρ : Option ℝ) (Ξ : ℂ → ℂ),
      P.Parameters χ ∧ ConductorIdeal χ f ∧ ‖ε‖ = 1 ∧
      (∀ t, ρ = some t → IdelicPower χ t) ∧
      Differentiable ℂ Ξ ∧ QuadraticStrip Ξ ∧
      ∀ s : ℂ, 1 < s.re →
        Ξ s = completedSeries χ P (conductorScale f) ρ s ∧
        Ξ (1-s) * ε = completedSeries χ⁻¹ P.dual (conductorScale f) (ρ.map Neg.neg) s

theorem ConductorIdeal.scale_pos {χ : HeckeCharacter K} {f : Ideal (𝓞 K)}
    (h : ConductorIdeal χ f) : 0 < conductorScale f := by
  unfold conductorScale
  have hd := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hf : 0 < Ideal.absNorm f := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h.1)
  exact mul_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hf)

theorem InfinityType.inv_entire (P : InfinityType K) :
    Differentiable ℂ (fun z => (P.profile z)⁻¹) := by
  have h (v : InfinitePlace K) : Differentiable ℂ (fun z => (P.factor v z)⁻¹) := by
    have ha : Differentiable ℂ (P.argument v) :=
      (differentiable_id.add_const _).add_const _
    unfold InfinityType.factor
    by_cases hv : v.IsReal
    · simp only [hv,ite_true]
      exact differentiable_Gammaℝ_inv.comp ha
    simp only [hv,ite_false]
    exact differentiable_Gammaℂ_inv.comp ha
  have hprod (S : Finset (InfinitePlace K)) :
      Differentiable ℂ (fun z => (∏ v ∈ S, P.factor v z)⁻¹) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty,inv_one]
      exact differentiable_const _
    | @insert a S ha ih =>
      simp only [Finset.prod_insert ha, mul_inv]
      exact (h a).mul ih
  exact hprod Finset.univ

theorem InfinityType.profile_ne_zero_right (P : InfinityType K) {s : ℂ}
    (hs : 1 < s.re) : P.profile s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro v _
  have h₀ : 0 ≤ P.offset v := by unfold InfinityType.offset; split <;> positivity
  have hr : 0 < (P.argument v s).re := by
    simp only [InfinityType.argument, add_re, mul_I_re, ofReal_im, neg_zero, ofReal_re]
    linarith
  unfold InfinityType.factor
  split
  · exact Gammaℝ_ne_zero_of_re_pos hr
  rw [← Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hr)
    (Gammaℝ_ne_zero_of_re_pos (by rw [add_re,one_re]; linarith))

/-- Removing the conductor and the Gamma profile retains both polar factors. -/
def InfinityType.decomplete (P : InfinityType K) (q : ℝ) (Ξ : ℂ → ℂ) (s : ℂ) : ℂ :=
  ((q:ℂ)^(s/2))⁻¹ * (P.profile s)⁻¹ * Ξ s

variable {P : InfinityType K} {q : ℝ} {Ξ : ℂ → ℂ} {χ : HeckeCharacter K}
  {s ε : ℂ} {ρ : Option ℝ}

theorem InfinityType.decomplete_entire (P : InfinityType K)
    (hq : 0 < q) (hΞ : Differentiable ℂ Ξ) :
    Differentiable ℂ (P.decomplete q Ξ) := by
  have hq' : (q:ℂ) ≠ 0 := ofReal_ne_zero.mpr hq.ne'
  have hm : Differentiable ℂ (fun z : ℂ => ((q:ℂ)^(z/2))⁻¹) :=
    ((differentiable_id.div_const (2:ℂ)).const_cpow (.inl hq')).inv
      (fun z => cpow_ne_zero_iff.mpr (.inl hq'))
  exact (hm.mul P.inv_entire).mul hΞ

theorem QuadraticStrip.mul {f g : ℂ → ℂ} (hf : QuadraticStrip f) (hg : QuadraticStrip g) :
    QuadraticStrip (fun s => f s * g s) := by
  obtain ⟨A,B,hA,hB,h⟩ := hf
  obtain ⟨C,D,hC,hD,k⟩ := hg
  refine ⟨A*C,B+D,by positivity,by positivity,fun s hs => ?_⟩
  rw [norm_mul,add_mul,Real.exp_add,mul_mul_mul_comm A C]
  exact mul_le_mul (h s hs) (k s hs) (norm_nonneg _) (by positivity)

theorem InfinityType.decomplete_strip (P : InfinityType K)
    (hq : 0 < q) (hΞ : QuadraticStrip Ξ) : QuadraticStrip (P.decomplete q Ξ) :=
  ((QuadraticOrder.inv_half_power hq).mul P.quadratic_profile).strip.mul hΞ

theorem InfinityType.decomplete_right (hq : 0 < q) (hs : 1 < s.re)
    (h : Ξ s = completedSeries χ P q ρ s) :
    P.decomplete q Ξ s = (∑' J, idealTerm χ s J) * completionPoles ρ s := by
  have ha : (q:ℂ)^(s/2) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hq.ne'))
  have hb := P.profile_ne_zero_right hs
  rw [InfinityType.decomplete,h,completedSeries]
  field_simp

theorem InfinityType.decomplete_left (hq : 0 < q) (hε : ‖ε‖ = 1)
    (h : Ξ s * ε = completedSeries χ⁻¹ P.dual q (ρ.map Neg.neg) (1-s)) :
    P.decomplete q Ξ s =
      ((P.profile s)⁻¹ * P.dual.profile (1-s) * (∑' J, idealTerm χ⁻¹ (1-s) J)) /
        (ε * (q:ℂ)^(s-1/2)) * completionPoles ρ s := by
  have hε' : ε ≠ 0 := norm_ne_zero_iff.mp (by rw [hε]; exact one_ne_zero)
  have hq' : (q:ℂ) ≠ 0 := ofReal_ne_zero.mpr hq.ne'
  have hp : ((q:ℂ)^(s/2))⁻¹ * (q:ℂ)^((1-s)/2) = ((q:ℂ)^(s-1/2))⁻¹ := by
    rw [← cpow_neg,← cpow_add _ _ hq',← cpow_neg]
    congr 1
    ring
  have h' := (eq_div_iff hε').mpr h
  rw [InfinityType.decomplete,h',completedSeries,completionPoles_reflection,div_eq_mul_inv _ ε,
    div_eq_mul_inv _ (ε * _),mul_inv,← hp]
  ring

end SarnakK.Hecke
