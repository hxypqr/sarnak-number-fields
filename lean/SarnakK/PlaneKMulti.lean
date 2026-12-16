module

public import SarnakK.PlaneKMultiStep

/-!
# Simultaneous Freiman restrictions of higher derivative spectra

The energy estimate for every restriction permits successive thinning
of coordinate lines. Each previously enforced relation is hereditary.
The density cost is a fixed iteration of polynomial losses.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative

variable {G : Type} [AddCommGroup G] [Fintype G] {d m : ℕ}
  {H A : Set (Fin (d+1) → G)} {ψ : (Fin (d+1) → G) → AddChar G ℂ}
  {f : G → ℂ} {δ α : ℝ}

def multiDensity : ℕ → ℕ → ℝ → ℝ
  | 0, _, δ => δ/2
  | n+1, m, δ => lineDensity m δ (multiDensity n m δ) * (multiDensity n m δ/2)

theorem multiDensity_pos (n m : ℕ) (hd : 0 < δ) : 0 < multiDensity n m δ := by
  induction n with
  | zero => rw [multiDensity]; positivity
  | succ n ih => rw [multiDensity]; exact mul_pos (lineDensity_pos m hd ih) (by positivity)

theorem SpectrumGraph.freiman_directions (h : SpectrumGraph f δ H ψ)
    (hm : 0 < m) (hd : 0 < δ) (J : Finset (Fin (d+1))) :
    ∃ A ⊆ H, multiDensity J.card m δ ≤ density A ∧ ∀ j ∈ J, FreimanLines ψ m A j := by
  induction J using Finset.induction_on with
  | empty => exact ⟨H,Set.Subset.rfl,h.many,by simp⟩
  | @insert j J hj ih =>
    obtain ⟨A,hA,ha,hf⟩ := ih
    obtain ⟨B,hB,hb,hj'⟩ := h.thin_direction hm hd (multiDensity_pos _ _ hd) hA ha j
    refine ⟨B,hB.trans hA,?_,fun k hk => ?_⟩
    · rw [Finset.card_insert_of_notMem hj,multiDensity]
      exact hb
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact hj'
    exact (hf k hk).mono hB

theorem SpectrumGraph.freiman (h : SpectrumGraph f δ H ψ)
    (hm : 0 < m) (hd : 0 < δ) :
    ∃ A ⊆ H, multiDensity (d+1) m δ ≤ density A ∧
      ∀ j b, FreimanOn (ψ ∘ insert j b) m (Derivative.line A j b).toFinset := by
  obtain ⟨A,hA,ha,hf⟩ := h.freiman_directions hm hd Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at ha
  exact ⟨A,hA,ha,fun j => hf j (Finset.mem_univ _)⟩

end SarnakK.Hecke.CoordinateInverse.Derivative
