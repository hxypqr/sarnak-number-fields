module

public import SarnakK.RealizeKStepFamily

/-!
# Derivative nilsequences with biased additive quadruples

At order k+2 an order-(k+1) filtered inverse theorem supplies a dense
family of nilsequences for the derivatives. Their signed quadruple
products have quantitative bias on the corresponding overlaps. The
unconditional order-three theorem gives this conclusion at order four.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse

variable {N k z r s D C : ℕ} {f : ℤ → ℝ}

namespace Step

def NilWord (s D : ℕ) (w : ℤ → ℂ) : Prop :=
  ∃ r ≤ D, ∃ T : Table r s D, ∃ F : T.G → ℂ, T.Test F ∧
    ∃ g : ℤ → T.G, T.Adapted g ∧ ∀ n, w n = F (g n)

theorem NilWord.bound {w : ℤ → ℂ} (hw : NilWord s D w) (n : ℤ) : ‖w n‖ ≤ 1 := by
  obtain ⟨_,_,_,_,hF,_,_,he⟩ := hw
  rw [he]
  exact hF.unit _

theorem nilword (T : Table r s D) (hr : r ≤ D) (hd : 0 < D)
    {F : T.G → ℂ} (hF : T.BoundedTest F) {g : ℤ → T.G} (hg : T.Adapted g)
    (hc : (D:ℝ)⁻¹ ≤ ‖𝔼 n ∈ positiveInterval N, (f n:ℂ) * F (g n)‖) :
    ∃ w, NilWord s D w ∧ (∀ n ∈ positiveInterval N, ‖w n‖ ≤ 1) ∧
      ((D:ℝ)⁻¹)^2 ≤ ‖𝔼 n ∈ positiveInterval N, (f n:ℂ) * w n‖ := by
  have hf : T.Test (fun x => F x / D) := by
    refine ⟨fun x => ?_,fun x a ha => congrArg (fun t : ℂ => t / D) (hF.periodic x a ha),
      fun x y => ?_⟩
    · rw [norm_div,Complex.norm_natCast]
      exact (div_le_one (Nat.cast_pos.mpr hd)).mpr (hF.bound _)
    rw [← sub_div,norm_div,Complex.norm_natCast]
    exact (div_le_self (norm_nonneg _) (Nat.one_le_cast.mpr hd)).trans (hF.lip _ _)
  refine ⟨fun n => F (g n) / D,⟨r,hr,T,_,hf,g,hg,fun _ => rfl⟩,fun _ _ => hf.unit _,?_⟩
  simp only [← mul_div_assoc,← Finset.expect_div,norm_div,Complex.norm_natCast]
  rw [pow_two,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hc (Nat.cast_nonneg D)

def DerivativesAt (k s C : ℕ) : Prop :=
  ∀ z : ℕ, 0 < z → ∀ N : ℕ, budget C (shiftCost k z) ≤ N →
    ∀ f : ℤ → ℝ, (∀ n ∈ positiveInterval N, |f n| ≤ 1) →
      (z:ℝ)⁻¹/2 ≤ boxUniformity (positiveInterval N) (k+2) f →
      ∃ A W, IntegerFamily N f (NilWord s (budget C (shiftCost k z)))
        ((shiftCost k z:ℝ)⁻¹/2) (((budget C (shiftCost k z):ℝ)⁻¹)^2) A W

end Step

theorem FilteredAt.derivatives (hi : FilteredAt (k+1) s C) :
    Step.DerivativesAt k s C := by
  intro z hz N hN f hf hu
  have hd := budget_two C (Step.shiftCost k z)
  have hD : 0 < budget C (Step.shiftCost k z) := by omega
  let : NeZero N := ⟨(hD.trans_le hN).ne'⟩
  refine Step.interval_from_lower hz hf (by positivity) hu ?_
  intro u h1 h2
  obtain ⟨r,hr,T,F,hF,g,hg,hc⟩ := (hi _ (Step.shiftCost_pos k hz)).2 N hN u h1 h2
  exact Step.nilword T hr hD hF hg hc

theorem order_four_derivatives : ∃ C, Step.DerivativesAt 2 2 C := by
  obtain ⟨C,hC⟩ := filtered_three
  exact ⟨C,hC.derivatives⟩

end SarnakK.Hecke.CoordinateInverse
