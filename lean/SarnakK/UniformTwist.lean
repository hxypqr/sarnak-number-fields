module

public import SarnakK.UnitCompact
public import SarnakK.PhaseLipschitz

/-!
# Uniformly bounded compensating characters

The target angular frequency can vary with the residue character.
Only the compensating factor enters the differentiated profile.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField SarnakK.ColourMatrix
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

theorem compact_compensator :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {b : ℕ}, 0 < b → ∀ η : MulChar (labelRing K b) ℂ,
    ∀ σ : ↥(normOne K) →ₜ* Circle, ∃ τ : ↥(normOne K) →ₜ* Circle,
      (∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * ((σ * τ) (normUnits K e) : ℂ) = 1) ∧
      ∀ u : ↥(normOne K), ‖((τ⁻¹) u : ℂ) - 1‖ ≤ C * ‖u.val.val - 1‖ := by
  obtain ⟨N,F,hF,he⟩ := unit_compact K
  obtain ⟨C,hC,hp⟩ := phase_uniform (fun p => (F p)⁻¹) hF.inv
  refine ⟨C,hC,?_⟩
  intro b hb η σ
  let : Finite (labelRing K b)ˣ := residue_units_finite K hb
  let : Fintype (labelRing K b)ˣ := Fintype.ofFinite _
  let ρ := (circleResidue η).comp (Units.map (reduceLabel K b).toMonoidHom)
  let φ := σ.toMonoidHom.comp (normUnits K)
  obtain ⟨p,hp'⟩ := he (ρ * φ)⁻¹
  refine ⟨F p,fun e => ?_,hp p⟩
  change ((ρ e * (φ e * F p (normUnits K e)) : Circle) : ℂ) = 1
  rw [hp' e]
  change ((ρ e * (φ e * (ρ e * φ e)⁻¹) : Circle) : ℂ) = 1
  rw [← mul_assoc,mul_inv_cancel,Circle.coe_one]

end SarnakK.Hecke
