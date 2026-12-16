module

public import SarnakK.RealizeKDerivativeIter
public import SarnakK.RealizeKDerivativeSelect

/-!
# Dense spectral graphs from every higher interval uniformity norm

For a large Gowers power at order d+3 one set of derivative frequencies
works in every one of its d+1 directions. On every line and every
restriction, the partial graph has normalized additive energy at least
the fourth power of its relative density times the frequency threshold.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators

variable {G : Type} [AddCommGroup G] [Fintype G] {d N z : ℕ}
  {f : G → ℂ} {δ : ℝ}

structure SpectrumGraph (f : G → ℂ) (δ : ℝ) (H : Set (Fin (d+1) → G))
    (ψ : (Fin (d+1) → G) → AddChar G ℂ) : Prop where
  many : δ/2 ≤ density H
  large : ∀ h ∈ H, δ/2 ≤ ‖coefficient (iter (d+1) f h) (ψ h)‖^2
  energy : ∀ j : Fin (d+1), ∀ h : Fin d → G, ∀ A : Set G, (∀ t ∈ A, insert j h t ∈ H) →
    (density A * (δ/2))^4 ≤ graphEnergy (ψ ∘ insert j h) A

theorem spectral_graph (hf : ∀ x, ‖f x‖ ≤ 1) (hd : 0 ≤ δ)
    (hu : δ ≤ gowersPower (d+2) f) :
    ∃ H : Set (Fin (d+1) → G), ∃ ψ, SpectrumGraph f δ H ψ := by
  rw [iter_average] at hu
  obtain ⟨H,ψ,hH,hψ⟩ := select_spectrum (fun h => iter_bound hf h) hu
  refine ⟨H,ψ,hH,hψ,?_⟩
  intro j h A hA
  refine spectrum_energy (iter_bound hf h) (by positivity) ?_
  intro t ht
  have hs := hψ (insert j h t) (hA t ht)
  rw [iter_insert] at hs
  exact hs

theorem interval_spectral_graph [NeZero N] {u : ℤ → ℝ} (hz : 0 < z)
    (hf : ∀ n ∈ positiveInterval N, |u n| ≤ 1)
    (hu : (z:ℝ)⁻¹/2 ≤ boxUniformity (positiveInterval N) (d+3) u) :
    ∃ H : Set (Fin (d+1) → ZMod (2*N)), ∃ ψ,
      SpectrumGraph (cyclic N u) (((4*z:ℝ)⁻¹)^(2^(d+3):ℕ)) H ψ :=
  spectral_graph (cyclic_bound hf) (by positivity) (cyclic_lower hz hu)

theorem first_spectral_graph (hf : ∀ x, ‖f x‖ ≤ 1) (hd : 0 ≤ δ)
    (hu : δ ≤ gowersPower 2 f) :
    ∃ H : Set G, ∃ ψ : G → AddChar G ℂ, δ/2 ≤ density H ∧
      (∀ h ∈ H, δ/2 ≤ ‖coefficient (multiplicativeDiff f h) (ψ h)‖^2) ∧
      ∀ A : Set G, A ⊆ H → (density A * (δ/2))^4 ≤ graphEnergy ψ A := by
  rw [gowersPower] at hu
  obtain ⟨H,ψ,hH,hψ⟩ := select_spectrum (diff_bound hf) hu
  exact ⟨H,ψ,hH,hψ,fun _ hA => spectrum_energy hf (by positivity) fun h ha => hψ h (hA ha)⟩

end SarnakK.Hecke.CoordinateInverse.Derivative
