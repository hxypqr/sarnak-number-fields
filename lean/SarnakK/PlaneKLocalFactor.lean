module

public import SarnakK.PlaneKLocalProduct
public import SarnakK.RealizeKPhase

/-!
# Removing the affine offset and integrating a local phase

A translated derivative weight on a small rectangle has a single
affine offset. The primitive contributes one factor on each axis and
one on the sum coordinate.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {S : Finset (AddChar G ℂ)} {r : ℕ}
  {B : Finset G} {f g α : G → ℂ} {φ ψ : G → AddChar G ℂ} {δ η τ σ : ℝ}

theorem localized_factor {A U : Set G} (a x : G)
    (h : LocallyAdditive φ U)
    (he : ∀ z, α z ≠ 0 → ∀ w, α w ≠ 0 → φ (z-w) = ψ z - ψ w)
    (hA : A ⊆ U) (hd : ∀ u ∈ A, ∀ v ∈ A, u-v ∈ U)
    (ha : ∀ u, ‖α u‖ ≤ 1) (hg : ∀ v, ‖g v‖ ≤ 1) :
    ∃ P R : G → ℂ, (∀ u, ‖P u‖ ≤ 1) ∧ (∀ v, ‖R v‖ ≤ 1) ∧
      ∀ u ∈ A, ∀ v, weighted α ψ g (a+u) (x+v) = P u * R v * φ u v := by
  obtain ⟨θ,hθ⟩ := common_offset (s := fun i : A => i.val) h he
    (fun i => hA i.property) (fun i j => hd _ i.property _ j.property) a
  refine ⟨fun u => α (a+u)*ψ (a+u) x,fun v => g (x+v)*θ v,fun u => ?_,fun v => ?_,
    fun u hu v => ?_⟩
  · rw [norm_mul,AddChar.norm_apply,mul_one]; exact ha _
  · rw [norm_mul,AddChar.norm_apply,mul_one]; exact hg _
  by_cases hz : α (a+u) = 0
  · simp [weighted,hz]
  have hψ : ψ (a+u) = θ + φ u := hθ ⟨u,hu⟩ hz
  change weighted α ψ g (a+u) (x+v) = α (a+u)*ψ (a+u) x*(g (x+v)*θ v)*φ u v
  rw [weighted,AddChar.map_add_eq_mul,hψ,AddChar.add_apply _ _ v]
  ring

theorem local_phase_error {p q t z : ℂ} {a b c : ℝ}
    (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    {χ : ℂ} (hχ : ‖Torus.phase (c-a-b) - χ‖ ≤ δ/4)
    (ht : ‖t-1‖ ≤ δ/4) :
    ‖p*q*χ*z - (p*Torus.phase (-a))*(q*Torus.phase (-b))*(z*Torus.phase c*t)‖ ≤ δ/2 := by
  have he : p*q*χ*z - (p*Torus.phase (-a))*(q*Torus.phase (-b))*(z*Torus.phase c*t) =
      p*q*z*((χ - Torus.phase (c-a-b)) + Torus.phase (c-a-b)*(1-t)) := by
    simp only [sub_eq_add_neg,Torus.phase_add]
    ring
  rw [he,norm_mul]
  have h : ‖p*q*z‖ ≤ 1 := by
    rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_right (by positivity) hz).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hq).trans hp)
  refine (mul_le_of_le_one_left (norm_nonneg _) h).trans ((norm_add_le ..).trans ?_)
  rw [norm_sub_rev,norm_mul,Torus.phase_norm,one_mul,norm_sub_rev (1:ℂ)]
  linarith

end SarnakK.Hecke.CoordinateInverse.Derivative
