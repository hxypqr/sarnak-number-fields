module

public import SarnakK.RealizeKBohrGlobal

/-!
# Symmetry on an ordinary Bohr neighbourhood

The refined frequency set adds fewer than L characters. Its radius
costs one exponential in the original rank from the cutoff argument.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]
  {S : Finset (AddChar G ℂ)} {ρ ε η : ℝ} {φ : G → AddChar G ℂ}
  {L M : ℕ}

theorem symmetry (h : LocallyAdditive φ (bohr S (1/4)))
    (hs : SkewBound φ (bohr S (1/4)) η)
    (hη : 0 < η) (hε : 0 < ε) (hl : 0 < L) (hm : 0 < M)
    (hl' : (L:ℝ)⁻¹ < η/2) (hm' : 8 ≤ η * (M * ε)) (hr : 0 ≤ ρ)
    (hρ : (L:ℝ)*(M*ρ) ≤ 1/16) (ht : 8*ρ/wavePrice S.card + ρ ≤ ε/2) :
    ∃ T : Finset (AddChar G ℂ), T.card ≤ S.card + L ∧ S ⊆ T ∧
      ∀ x ∈ bohr T ρ, ∀ y ∈ bohr T ρ, ‖φ x y - φ y x‖ ≤ ε := by
  obtain ⟨W,hW,_,hw⟩ := symmetry_tests h hs hη hε hl hm hl' hm' hr hρ
  obtain ⟨T,hT,hst,ht'⟩ := global_tests h W
  have hρ' : ρ ≤ 1/16 :=
    (le_mul_of_one_le_left hr (Nat.one_le_cast.mpr hm)).trans
      ((le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr hl)).trans hρ)
  have hb : bohr T ρ ⊆ bohr S ρ := fun _ hx χ hχ => hx χ (hst hχ)
  refine ⟨T,hT.trans (Nat.add_le_add_left hW.le _),hst,fun x hx y hy => ?_⟩
  rw [← sub_phase_distance (AddChar.norm_apply _ _)]
  exact hw x (bohr_mono hρ' (hb hx))
    (fun w h' => (ht' ρ hr (by linarith) x hx w h').trans ht) y (hb hy)

end SarnakK.Hecke.CoordinateInverse.Derivative
