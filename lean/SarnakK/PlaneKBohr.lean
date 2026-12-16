module

public import SarnakK.PlaneKBohrSpectrum

/-!
# Bogolyubov's lemma in a finite abelian group

A set of density δ has its fourfold difference set containing the
Bohr neighbourhood of radius 1/4 for at most 8/δ³ characters.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open Finset
open scoped Classical BigOperators ComplexConjugate _root_.Pointwise

variable {G : Type} [AddCommGroup G] [Fintype G] {δ : ℝ} {f : G → ℂ}

theorem bogolyubov [DecidableEq G] {A : Finset G} (hδ : 0 < δ)
    (ha : δ*Fintype.card G ≤ (A.card:ℝ)) :
    ∃ S : Finset (AddChar G ℂ), (S.card:ℝ) ≤ 8/δ^3 ∧
      ∀ x : G, (∀ χ ∈ S, ‖χ x - 1‖ ≤ 1/4) → x ∈ A+A-(A+A) := by
  let f : G → ℂ := fun x => if x ∈ A then 1 else 0
  have h₀ (x : G) : ‖f x‖ ≤ 1 := by unfold f; split <;> simp
  have hm : ‖coefficient f 0‖ = (A.card:ℝ) / Fintype.card G := by
    change ‖𝔼 x, f x * 1‖ = _
    simp only [f,mul_one,Fintype.expect_eq_sum_div_card,Finset.sum_boole,
      filter_mem_eq_inter,univ_inter,norm_div,Complex.norm_natCast]
  have hh : δ ≤ ‖coefficient f 0‖ := by
    rw [hm]
    exact (le_div_iff₀ (by positivity)).mpr ha
  have h₂ : (𝔼 y, ‖f y‖^2) ≤ ‖coefficient f 0‖ := by
    rw [hm,Fintype.expect_eq_sum_div_card]
    simp only [f,apply_ite norm,norm_one,norm_zero,ite_pow,one_pow,
      zero_pow (by decide : 2 ≠ 0),Finset.sum_boole,filter_mem_eq_inter,univ_inter,le_refl]
  refine ⟨spectrum f δ,spectrum_card hδ h₀,fun x hx => double_support ?_
    (spectrum_support hδ hh h₂ hx)⟩
  intro y hy
  exact of_not_not fun hn => hy (ite_eq_right hn)

end SarnakK.Hecke.CoordinateInverse.Derivative
