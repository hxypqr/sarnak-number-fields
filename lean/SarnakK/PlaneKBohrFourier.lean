module

public import SarnakK.RealizeKFourier

/-!
# The Fourier expansion of an iterated autocorrelation
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open Finset
open scoped Classical BigOperators ComplexConjugate _root_.Pointwise

variable {G : Type} [AddCommGroup G] [Fintype G] {δ : ℝ} {f : G → ℂ}

theorem shifted_coefficient (f : G → ℂ) (x : G) (χ : AddChar G ℂ) :
    coefficient (fun t => f (t-x)) χ = coefficient f χ * χ x := by
  rw [coefficient,coefficient,Finset.expect_mul]
  refine Fintype.expect_equiv (Equiv.subRight x) _ _ fun t => ?_
  change f (t-x)*χ t = f (t-x)*χ (t-x)*χ x
  rw [mul_assoc,← χ.map_add_eq_mul,sub_add_cancel]

theorem fourier_shift (f : G → ℂ) (x : G) :
    (∑ χ : AddChar G ℂ, coefficient f χ * χ x) = f (-x) := by
  simpa only [shifted_coefficient,zero_sub] using sum_coefficient (fun t => f (t-x))

theorem fourier_double (f : G → ℂ) (x : G) :
    (∑ χ : AddChar G ℂ, ((‖coefficient f χ‖^4:ℝ):ℂ) * χ x) =
      autocorrelation (autocorrelation f) (-x) := by
  rw [← fourier_shift (autocorrelation (autocorrelation f)) x]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [coefficient_auto,coefficient_auto,Complex.mul_conj',Complex.mul_conj',
    norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),Complex.ofReal_pow,Complex.ofReal_pow]
  ring

theorem exists_diff {x : G} (h : autocorrelation f x ≠ 0) :
    ∃ y : G, f (y+x) ≠ 0 ∧ f y ≠ 0 := by
  by_contra! hh
  refine h ?_
  have hd (y : G) : multiplicativeDiff f x y = 0 := by
    by_cases he : f (y+x) = 0
    · rw [multiplicativeDiff,he,zero_mul]
    rw [multiplicativeDiff,hh y he,map_zero,mul_zero]
  simp only [autocorrelation,hd,Finset.expect_const_zero]

theorem double_support [DecidableEq G] {A : Finset G} {x : G}
    (hf : ∀ y, f y ≠ 0 → y ∈ A) (h : autocorrelation (autocorrelation f) (-x) ≠ 0) :
    x ∈ A+A-(A+A) := by
  obtain ⟨d,ha,hb⟩ := exists_diff h
  obtain ⟨a,ha₁,ha₂⟩ := exists_diff ha
  obtain ⟨b,hb₁,hb₂⟩ := exists_diff hb
  exact mem_sub.mpr ⟨_,add_mem_add (hf _ ha₂) (hf _ hb₁),
    _,add_mem_add (hf _ ha₁) (hf _ hb₂),by abel⟩

end SarnakK.Hecke.CoordinateInverse.Derivative
