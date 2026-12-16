module

public import SarnakK.PlaneKLocalFactor

/-!
# Local Fourier extraction from an approximate primitive
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {S : Finset (AddChar G ℂ)} {r : ℕ}
  {B : Finset G} {f g α : G → ℂ} {φ ψ : G → AddChar G ℂ} {δ η τ σ : ℝ}

theorem local_convolution_frequency {A U : Set G} {q : G → ℝ} {t : G → ℂ}
    (h : LocallyAdditive φ U)
    (he : ∀ z, α z ≠ 0 → ∀ w, α w ≠ 0 → φ (z-w) = ψ z - ψ w)
    (hA : A ⊆ U) (hu : ∀ u ∈ A, ∀ v ∈ A, u-v ∈ U)
    (ha : ∀ u, ‖α u‖ ≤ 1) (hg : ∀ v, ‖g v‖ ≤ 1) (hf : ∀ u, ‖f u‖ ≤ 1)
    (hd : 0 < δ) (hm : δ ≤ ‖𝔼 a, 𝔼 x, weighted α ψ g a x * f (x+a)‖)
    (hmass : 0 < density A)
    (hp : ∀ u ∈ A, ∀ v ∈ A, ‖Torus.phase (q (u+v) - q u - q v) - φ u v‖ ≤ δ/4)
    (ht : ∀ u ∈ A, ∀ v ∈ A, ‖t (u+v) - 1‖ ≤ δ/4) :
    ∃ (y : G) (χ : AddChar G ℂ), density A * (δ/2) ≤
      ‖coefficient (fun z => f (y+z)*Torus.phase (q z)*t z) χ‖ := by
  obtain ⟨a,x,hax⟩ := localized_mean A hm
  obtain ⟨P,R,hP,hR,hw⟩ := localized_factor a x h he hA hu ha hg
  refine ⟨x+a,localized_product
    (a := fun u => P u * Torus.phase (-q u)) (b := fun v => R v * Torus.phase (-q v))
    (F := fun u v => weighted α ψ g (a+u) (x+v) * f ((x+v)+(a+u)))
    (fun u => ?_) (fun v => ?_) hmass hd ?_ hax⟩
  · rw [norm_mul,Torus.phase_norm,mul_one]; exact hP _
  · rw [norm_mul,Torus.phase_norm,mul_one]; exact hR _
  intro u hu v hv
  rw [hw u hu,show (x+v)+(a+u) = x+a+(u+v) by abel]
  exact local_phase_error (hP _) (hR _) (hf _) (hp u hu v hv) (ht u hu v hv)

end SarnakK.Hecke.CoordinateInverse.Derivative
