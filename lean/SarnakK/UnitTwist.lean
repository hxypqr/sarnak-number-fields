module

public import SarnakK.NormOne
public import SarnakK.TorsionTwist
public import SarnakK.RayUnits

/-!
# A compatible angular character for every residue twist

First match the character on roots of unity. The remaining character
is trivial on torsion. Prescribe arguments for the fundamental units
and interpolate by a real linear functional on the logarithmic space.
This construction includes unit rank zero.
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

private theorem normOne_nonzero (x : ↥(normOne K)) : mixedEmbedding.norm x.val.val ≠ 0 :=
  ne_of_eq_of_ne (show mixedEmbedding.norm x.val.val = 1 from x.property) one_ne_zero

theorem normOne_log_continuous (K : Type) [Field K] [NumberField K] :
    Continuous (fun u : ↥(normOne K) => logMap u.val.val) := by
  have hv : Continuous (fun u : ↥(normOne K) => u.val.val) :=
    Units.continuous_val.comp continuous_subtype_val
  apply continuous_pi
  intro w
  have he (u : ↥(normOne K)) :
      logMap u.val.val w =
      InfinitePlace.mult w.val * Real.log (normAtPlace w.val u.val.val) :=
    logMap_apply_of_norm_eq_one (x := u.val.val) u.property w
  simp_rw [he]
  exact continuous_const.mul (((continuous_normAtPlace w.val).comp hv).log
    (fun u => mixedEmbedding.norm_ne_zero_iff.mp (normOne_nonzero u) w.val))

def logTwist (L : logSpace K →ₗ[ℝ] ℝ) : ↥(normOne K) →ₜ* Circle where
  toFun u := Circle.exp (L (logMap u.val.val))
  map_one' := by
    change Circle.exp (L (logMap (1 : mixedSpace K))) = 1
    rw [logMap_one, map_zero, Circle.exp_zero]
  map_mul' x y := by
    change Circle.exp (L (logMap (x.val.val * y.val.val))) =
      Circle.exp (L (logMap x.val.val)) * Circle.exp (L (logMap y.val.val))
    rw [logMap_mul (normOne_nonzero x) (normOne_nonzero y), map_add, Circle.exp_add]
  continuous_toFun := Circle.exp.continuous.comp
    (L.continuous_of_finiteDimensional.comp (normOne_log_continuous K))

theorem interpolate_units (ρ : (𝓞 K)ˣ →* Circle)
    (ht : ∀ e : (𝓞 K)ˣ, e ∈ torsion K → ρ e = 1) :
    ∃ L : logSpace K →ₗ[ℝ] ℝ, ∀ e : (𝓞 K)ˣ, logTwist L (normUnits K e) = ρ e := by
  let B := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  let a (i : Fin (NumberField.Units.rank K)) := (ρ (fundSystem K i) : ℂ).arg
  let L : logSpace K →ₗ[ℝ] ℝ := B.constr ℝ a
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
    change Circle.exp (B.constr ℝ a (B i)) = _
    rw [B.constr_basis]
    exact Circle.exp_arg (ρ (fundSystem K i))
  refine ⟨L, fun e => ?_⟩
  change ψ e = ρ e
  obtain ⟨c, hc, _⟩ := exist_unique_eq_mul_prod K e
  rw [hc, map_mul, map_mul, hz c.1 c.1.property, map_prod, map_prod]
  simp only [map_zpow, hf]

/-- Every circle character of the integral units extends along the mixed embedding. -/
theorem extend_integral_units (ρ : (𝓞 K)ˣ →* Circle) :
    ∃ χ : ↥(normOne K) →ₜ* Circle, ∀ e : (𝓞 K)ˣ, χ (normUnits K e) = ρ e := by
  obtain ⟨τ, hτ⟩ := torsion_twist ρ
  let σ := ρ / (τ.toMonoidHom.comp (normUnits K))
  have ht (e : (𝓞 K)ˣ) (h : e ∈ torsion K) : σ e = 1 := by
    change ρ e / τ (normUnits K e) = 1
    rw [hτ e h, div_self']
  obtain ⟨L, hL⟩ := interpolate_units σ ht
  refine ⟨logTwist L * τ, fun e => ?_⟩
  change logTwist L (normUnits K e) * τ (normUnits K e) = ρ e
  rw [hL]
  exact div_mul_cancel (ρ e) (τ (normUnits K e))

open SarnakK.ColourMatrix

theorem unit_twist {b : ℕ} (hb : 0 < b) (η : MulChar (labelRing K b) ℂ) :
    ∃ χ : ↥(normOne K) →ₜ* Circle, ∀ e : (𝓞 K)ˣ,
      η (reduceLabel K b e.val) * (χ (normUnits K e) : ℂ) = 1 := by
  let : Finite (labelRing K b)ˣ := residue_units_finite K hb
  let : Fintype (labelRing K b)ˣ := Fintype.ofFinite _
  let ρ := (circleResidue η).comp (Units.map (reduceLabel K b).toMonoidHom)
  obtain ⟨χ, hχ⟩ := extend_integral_units ρ⁻¹
  refine ⟨χ, fun e => ?_⟩
  rw [hχ]
  change ((ρ e * (ρ e)⁻¹ : Circle) : ℂ) = 1
  rw [mul_inv_cancel, Circle.coe_one]

end SarnakK.Hecke
