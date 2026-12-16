module

public import SarnakK.DetectKTimeVariation

/-! # Large mean on one of a family of interior translates -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}


variable {Z W I : Type} [Fintype Z] [Fintype W] [Fintype I]
    [Nonempty Z] [Nonempty W] [Nonempty I]

omit [Nonempty Z] [Nonempty W] in
theorem sum_outside (f : Z → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) (E : W ↪ Z) :
    ‖(∑ z, f z) - ∑ w, f (E w)‖ ≤ (Fintype.card Z:ℝ)-Fintype.card W := by
  let S := Finset.univ.map E
  have ha : S ⊆ Finset.univ := Finset.subset_univ _
  have h : S.card = Fintype.card W := by simp [S]
  have he : (∑ z, f z) - ∑ w, f (E w) = ∑ z ∈ Finset.univ \ S, f z := by
    rw [← Finset.sum_sdiff ha,show (∑ z ∈ S, f z) = _ from Finset.sum_map _ E f,add_sub_cancel_right]
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun z _ => hf z)).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_sdiff_of_subset ha,
    Nat.cast_sub (Finset.card_le_card ha),h,Finset.card_univ]

theorem interior (f : Z → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) (E : I → W ↪ Z) :
    ‖𝔼 z, f z‖ ≤ ‖𝔼 w, 𝔼 i, f (E i w)‖ +
      ((Fintype.card Z:ℝ)-Fintype.card W)/Fintype.card Z := by
  let a := 𝔼 w, 𝔼 i, f (E i w)
  have hz : 0 < (Fintype.card Z:ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : (Fintype.card W:ℝ) ≤ Fintype.card Z := by
    exact_mod_cast Fintype.card_le_of_embedding (E (Classical.arbitrary I))
  have he : a * Fintype.card W = 𝔼 i, ∑ w, f (E i w) := by
    unfold a
    rw [Finset.expect_comm,Finset.expect_mul]
    apply Finset.expect_congr rfl
    intro i _
    rw [Fintype.expect_eq_sum_div_card,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
  have hs : ‖(∑ z, f z) - a*Fintype.card W‖ ≤ (Fintype.card Z:ℝ)-Fintype.card W := by
    rw [he,← Fintype.expect_const (ι := I) (∑ z, f z),← Finset.expect_sub_distrib]
    exact Periodic.avg_norm _ fun i => sum_outside f hf (E i)
  rw [Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,
    div_le_iff₀ hz,add_mul,div_mul_cancel₀ _ hz.ne']
  refine (norm_le_norm_sub_add _ (a*Fintype.card W)).trans ?_
  rw [norm_mul,Complex.norm_natCast,add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left hc (norm_nonneg _)) hs

theorem interior_witness (f : Z → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) (E : I → W ↪ Z) {δ : ℝ}
    (hm : 2*δ ≤ ‖𝔼 z, f z‖)
    (hb : ((Fintype.card Z:ℝ)-Fintype.card W)/Fintype.card Z ≤ δ) :
    ∃ w, δ ≤ ‖𝔼 i, f (E i w)‖ := by
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image Finset.univ (fun w => ‖𝔼 i, f (E i w)‖)
    Finset.univ_nonempty
  refine ⟨w,?_⟩
  have hh := Periodic.avg_norm (fun w => 𝔼 i, f (E i w)) (fun w => hw w (Finset.mem_univ _))
  have h₁ := (interior f hf E).trans (add_le_add hh hb)
  linarith

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
