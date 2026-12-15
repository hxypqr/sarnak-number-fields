module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Pullback lattices in one homogeneous degree

The integer matrices act on coefficient columns. The old lattice is
`M ℤⁿ` and the next one is `M P ℤⁿ`. The Bézout coefficients below are
integer matrices, so the old level need not be coprime to the new label.
The graph argument must supply the compatible differences of the right
factors. Here we construct one correction for all those factors.
-/

@[expose] public section
noncomputable section
namespace SarnakK

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem lift_cofactor_commute {A X : Matrix ι ι ℤ}
    (ha : A.det ≠ 0) (h : A * X = X * A) :
    A.adjugate * X = X * A.adjugate := by
  have hr : IsLeftRegular A.det := fun _ _ e => mul_left_cancel₀ ha e
  refine (Matrix.isRegular_of_isLeftRegular_det hr).left ?_
  change A * (A.adjugate * X) = A * (X * A.adjugate)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc A X, h, Matrix.mul_assoc X,
      Matrix.mul_adjugate, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

/-- Bézout coefficients that commute with every matrix commuting with
the respective substitution. -/
theorem lift_matrix_bezout (A B : Matrix ι ι ℤ)
    (ha : A.det ≠ 0) (hb : B.det ≠ 0) (hc : IsCoprime A.det B.det) :
    ∃ U V : Matrix ι ι ℤ, U * A + V * B = 1 ∧
      (∀ X, A * X = X * A → U * X = X * U) ∧
      (∀ X, B * X = X * B → V * X = X * V) := by
  obtain ⟨u, v, huv⟩ := hc
  refine ⟨u • A.adjugate, v • B.adjugate, ?_, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.adjugate_mul, Matrix.adjugate_mul,
        smul_smul, smul_smul, ← add_smul, huv, one_smul]
  · intro X h
    rw [Matrix.smul_mul, Matrix.mul_smul, lift_cofactor_commute ha h]
  · intro X h
    rw [Matrix.smul_mul, Matrix.mul_smul, lift_cofactor_commute hb h]

omit [DecidableEq ι] in
private theorem lift_map_column {R : Type*} [CommRing R] (f : ℤ →+* R)
    (A : Matrix ι ι ℤ) (v : ι → ℤ) :
    A.map f *ᵥ (f ∘ v) = f ∘ (A *ᵥ v) := by
  funext i
  exact (f.map_mulVec A v i).symm

/-- The two pullbacks of the old lattice intersect in the old lattice.
The coefficient column may lie in any commutative ring, including ℚ or ℝ. -/
theorem lift_lattice_intersection {R : Type*} [CommRing R] (f : ℤ →+* R)
    (M A B : Matrix ι ι ℤ) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (hc : IsCoprime A.det B.det) (ham : A * M = M * A) (hbm : B * M = M * B)
    (x : ι → R) :
    ((∃ u : ι → ℤ, A.map f *ᵥ x = f ∘ (M *ᵥ u)) ∧
      (∃ v : ι → ℤ, B.map f *ᵥ x = f ∘ (M *ᵥ v))) ↔
      ∃ w : ι → ℤ, x = f ∘ (M *ᵥ w) := by
  obtain ⟨U, V, huv, hu, hv⟩ := lift_matrix_bezout A B ha hb hc
  constructor
  · rintro ⟨⟨u, eu⟩, ⟨v, ev⟩⟩
    refine ⟨U *ᵥ u + V *ᵥ v, ?_⟩
    have h : U.map f * A.map f + V.map f * B.map f = 1 := by
      have e : f.mapMatrix (U * A + V * B) = f.mapMatrix (1 : Matrix ι ι ℤ) :=
        congrArg f.mapMatrix huv
      rw [map_add, map_mul, map_mul, map_one] at e
      exact e
    calc
      x = (U.map f * A.map f + V.map f * B.map f) *ᵥ x := by rw [h, one_mulVec]
      _ = f ∘ (U *ᵥ (M *ᵥ u)) + f ∘ (V *ᵥ (M *ᵥ v)) := by
        rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, eu, ev,
            lift_map_column, lift_map_column]
      _ = f ∘ (M *ᵥ (U *ᵥ u + V *ᵥ v)) := by
        rw [mulVec_mulVec, mulVec_mulVec, hu M ham, hv M hbm, mulVec_add,
            mulVec_mulVec, mulVec_mulVec]
        funext i
        simp only [Function.comp_apply, Pi.add_apply, map_add]
  · rintro ⟨w, rfl⟩
    refine ⟨⟨A *ᵥ w, ?_⟩, ⟨B *ᵥ w, ?_⟩⟩
    · rw [lift_map_column, mulVec_mulVec, mulVec_mulVec, ham]
    · rw [lift_map_column, mulVec_mulVec, mulVec_mulVec, hbm]

omit [DecidableEq ι] in
private theorem lift_swap_columns {A B : Matrix ι ι ℤ}
    (h : A * B = B * A) (x : ι → ℤ) :
    A *ᵥ (B *ᵥ x) = B *ᵥ (A *ᵥ x) := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec]

/-- A single correction works on the whole family. Only the determinant
of the distinguished label must be coprime to the next determinant.
The compatibility assumption compares each label to that one label. -/
theorem lift_crt_step {κ : Type*} (M P : Matrix ι ι ℤ)
    (A : κ → Matrix ι ι ℤ) (D : κ → ι → ℤ) (a : κ)
    (ha : (A a).det ≠ 0) (hp : P.det ≠ 0) (hc : IsCoprime (A a).det P.det)
    (ham : A a * M = M * A a) (hap : A a * P = P * A a)
    (hpm : P * M = M * P) (hai : ∀ i, A a * A i = A i * A a)
    (hd : ∀ i, ∃ w, D i = M *ᵥ w)
    (hcompat : ∀ i, ∃ z, A a *ᵥ D i - A i *ᵥ D a = (M * P) *ᵥ z) :
    ∃ τ : ι → ℤ, (∃ t, τ = M *ᵥ t) ∧
      ∀ i, ∃ y, D i + A i *ᵥ τ = (M * P) *ᵥ y := by
  obtain ⟨U, V, huv, hu, hv⟩ := lift_matrix_bezout (A a) P ha hp hc
  refine ⟨-(U *ᵥ D a), ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hd a
    exact ⟨-(U *ᵥ w), by rw [hw, lift_swap_columns (hu M ham), mulVec_neg]⟩
  intro i
  obtain ⟨z, hz⟩ := hcompat i
  obtain ⟨w, hw⟩ := hd i
  have hu' : U * (M * P) = M * P * U := by
    apply hu
    rw [← Matrix.mul_assoc, ham, Matrix.mul_assoc, hap, Matrix.mul_assoc]
  have hv' : V * (M * P) = M * P * V := by
    apply hv
    rw [← Matrix.mul_assoc, hpm]
  have hsum : U *ᵥ (A a *ᵥ D i) + V *ᵥ (P *ᵥ D i) = D i := by
    rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, huv, one_mulVec]
  have hlevel : P *ᵥ D i = (M * P) *ᵥ w := by rw [hw, mulVec_mulVec, hpm]
  refine ⟨U *ᵥ z + V *ᵥ w, ?_⟩
  calc
    D i + A i *ᵥ (-(U *ᵥ D a)) =
        U *ᵥ (A a *ᵥ D i - A i *ᵥ D a) + V *ᵥ (P *ᵥ D i) := by
      rw [mulVec_neg, lift_swap_columns (hu _ (hai i)).symm, mulVec_sub,
          sub_eq_add_neg, add_right_comm (U *ᵥ (A a *ᵥ D i)), hsum]
    _ = (M * P) *ᵥ (U *ᵥ z + V *ᵥ w) := by
      rw [hz, hlevel, lift_swap_columns hu', lift_swap_columns hv', mulVec_add]

end SarnakK
