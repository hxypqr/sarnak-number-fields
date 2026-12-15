module

public import SarnakK.SpectralTail

/-!
# Spectral expansion with a common vertex mass

Diagonalize the operator with entries m T(x,y), then divide each
orthonormal column by √m. This gives a real expansion of T itself
and an orthonormal basis for the measure assigning mass m to each
vertex. The measure need not be a probability measure.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V I : Type} [Fintype V] [Fintype I]

theorem weighted_spectrum {m : ℝ} (hm : 0 < m) (T : V → V → ℝ)
    (hs : ∀ x y, T x y = T y x) :
    ∃ (u : V → V → ℝ) (l : V → ℝ),
      (∀ i j, (m * ∑ x, u i x * u j x) = if i = j then (1 : ℝ) else 0) ∧
      (∀ x y, T x y = ∑ i, l i * (u i x * u i y)) := by
  let A : Matrix V V ℝ := fun x y => m * T x y
  have hA : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [A, star_trivial, hs j i]
  let U := hA.eigenvectorUnitary
  let v (i x : V) : ℝ := U x i
  have hv (i j : V) : (∑ x, v i x * v j x) = if i = j then (1 : ℝ) else 0 := by
    have h := congrArg (fun B : Matrix V V ℝ => B i j) (Unitary.coe_star_mul_self U)
    simpa only [v, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, star_trivial, Matrix.one_apply] using h
  have he (x y : V) : m * T x y =
      ∑ i, hA.eigenvalues i * (v i x * v i y) := by
    have h := congrArg (fun B : Matrix V V ℝ => B x y) hA.spectral_theorem
    dsimp only at h
    rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply] at h
    simp only [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      star_trivial, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] at h
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    unfold v U
    ring
  let u (i x : V) := v i x / Real.sqrt m
  have hu (i j x y : V) : m * (u i x * u j y) = v i x * v j y := by
    unfold u
    rw [div_mul_div_comm, ← sq, Real.sq_sqrt hm.le]
    field_simp
  refine ⟨u, hA.eigenvalues, ?_, ?_⟩
  · intro i j
    simp only [Finset.mul_sum, hu, hv]
  · intro x y
    apply mul_left_cancel₀ hm.ne'
    rw [he, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm m, hu]

theorem mode_pairing {m : ℝ} (u : I → V → ℝ)
    (ho : ∀ i j, (m * ∑ x, u i x * u j x) = if i = j then (1 : ℝ) else 0)
    (c : I → ℝ) (i : I) :
    projection m u (fun x => ∑ j, c j * u j x) i = c i := by
  unfold projection
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (j : I) : (∑ x, m * (u i x * (c j * u j x))) =
      c j * (m * ∑ x, u i x * u j x) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp [h, ho]

theorem eigen_equation {m : ℝ} (T : V → V → ℝ) (u : I → V → ℝ) (l : I → ℝ)
    (ho : ∀ i j, (m * ∑ x, u i x * u j x) = if i = j then (1 : ℝ) else 0)
    (hT : ∀ x y, T x y = ∑ i, l i * (u i x * u i y)) (i : I) (x : V) :
    step m T (u i) x = l i * u i x := by
  have h := mode_pairing u ho (fun j => l j * u j x) i
  unfold step
  refine Eq.trans ?_ h
  unfold projection
  apply congrArg (m * ·)
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hT, mul_comm (u i y)]
  simp only [mul_assoc]

theorem retained_mass (m : ℝ) (u : I → V → ℝ) (l : I → ℝ)
    (hn : ∀ i, (m * ∑ x, u i x ^ 2) = 1) :
    (m * ∑ x, diagWeight (fun i y => l i * u i y) x) =
      m * Fintype.card V + ∑ i, l i ^ 2 := by
  simp only [diagWeight, mul_pow, Finset.sum_add_distrib, mul_add]
  rw [Finset.sum_comm]
  have h (i : I) : (m * ∑ x, l i ^ 2 * u i x ^ 2) = l i ^ 2 := by
    rw [← Finset.mul_sum, mul_left_comm, hn, mul_one]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Finset.mul_sum]
  simp only [h]

end SarnakK.RobustSet
