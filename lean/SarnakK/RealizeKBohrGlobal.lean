module

public import SarnakK.RealizeKBohrLarge

/-!
# Replacing local tests by global characters

The large Fourier coefficient transfers the cutoff translation error to
a pointwise estimate for the local character. One ordinary character
per test controls the same symmetry defect on a smaller Bohr set.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]
  {S : Finset (AddChar G ℂ)} {φ : G → AddChar G ℂ} {ρ ε : ℝ}

theorem translate_coefficient {g : G → ℂ} (χ : AddChar G ℂ)
    {x : G} {z : ℂ} (he : ∀ y, ‖g (y+x) - g y*z‖ ≤ ε) :
    ‖coefficient g χ‖ * ‖z * χ x - 1‖ ≤ ε := by
  have hs : coefficient g χ = 𝔼 y, g (y+x)*χ (y+x) :=
    (Fintype.expect_equiv (Equiv.addRight x) _ (fun a => g a * χ a) (fun _ => rfl)).symm
  rw [← norm_mul,mul_sub_one,norm_sub_rev]
  conv_lhs => arg 1; lhs; rw [hs]
  rw [coefficient,Finset.expect_mul,← Finset.expect_sub_distrib]
  refine (norm_average _).trans (Finset.expect_le Finset.univ_nonempty fun y _ => ?_)
  rw [show g (y+x)*χ (y+x) - g y*χ y*(z*χ x) = (g (y+x)-g y*z)*χ (y+x) by
    rw [AddChar.map_add_eq_mul]; ring,norm_mul,AddChar.norm_apply,mul_one]
  exact he _

theorem global_test (hφ : LocallyAdditive φ (bohr S (1/4)))
    (w : G) : ∃ χ : AddChar G ℂ, ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1/8 →
      ∀ x ∈ bohr S ρ, ‖χ x - 1‖ ≤ ρ →
        ‖skew φ x w - 1‖ ≤ 8*ρ/wavePrice S.card + ρ := by
  obtain ⟨χ,hχ⟩ := localWave_large hφ w
  refine ⟨χ,fun ρ hr hr' x hx hχ' => ?_⟩
  have h := translate_coefficient χ (localWave_change w hφ hr hr' hx)
  have hp : ‖skew φ x w * χ x - 1‖ ≤ 8*ρ/wavePrice S.card := by
    rw [le_div_iff₀ (wavePrice_pos _),mul_comm]
    exact (mul_le_mul_of_nonneg_right hχ (norm_nonneg _)).trans h
  rw [← mul_one ‖skew φ x w - 1‖,← AddChar.norm_apply χ x,← norm_mul,sub_one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans (add_le_add hp ?_)
  rwa [norm_sub_rev]

theorem global_tests (hφ : LocallyAdditive φ (bohr S (1/4))) (W : Finset G) :
    ∃ T : Finset (AddChar G ℂ), T.card ≤ S.card + W.card ∧ S ⊆ T ∧
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1/8 → ∀ x ∈ bohr T ρ, ∀ w ∈ W,
        ‖skew φ x w - 1‖ ≤ 8*ρ/wavePrice S.card + ρ := by
  choose χ hχ using global_test hφ
  refine ⟨S ∪ W.image χ,(Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _),Finset.subset_union_left,?_⟩
  intro ρ hr hr' x hx w hw
  exact hχ w ρ hr hr' x (fun _ h => hx _ (Finset.mem_union_left _ h))
    (hx _ (Finset.mem_union_right _ (Finset.mem_image_of_mem χ hw)))

end SarnakK.Hecke.CoordinateInverse.Derivative
