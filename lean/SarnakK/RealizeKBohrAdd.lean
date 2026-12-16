module

public import SarnakK.RealizeKSkew

/-!
# Adding and subtracting points of a chordal Bohr neighbourhood
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] {S : Finset (AddChar G ℂ)} {ρ σ : ℝ}
  {x y : G}

theorem norm_mul_sub_one {u v : ℂ} (hu : ‖u‖ = 1) :
    ‖u*v-1‖ ≤ ‖u-1‖ + ‖v-1‖ := by
  rw [show u*v-1 = (u-1) + u*(v-1) by ring]
  exact (norm_add_le _ _).trans (by rw [norm_mul,hu,one_mul])

theorem bohr_mono (h : ρ ≤ σ) : bohr S ρ ⊆ bohr S σ :=
  fun _ hx χ hχ => (hx χ hχ).trans h

theorem bohr_zero (h : 0 ≤ ρ) : (0:G) ∈ bohr S ρ := by
  intro χ _
  simpa using h

variable [Fintype G]

theorem bohr_add (hx : x ∈ bohr S ρ) (hy : y ∈ bohr S σ) :
    x+y ∈ bohr S (ρ+σ) := by
  intro χ hχ
  rw [AddChar.map_add_eq_mul]
  exact (norm_mul_sub_one (AddChar.norm_apply _ _)).trans (add_le_add (hx _ hχ) (hy _ hχ))

theorem bohr_neg (hx : x ∈ bohr S ρ) : -x ∈ bohr S ρ := by
  intro χ hχ
  rw [AddChar.map_neg_eq_conj,← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj]
  exact hx χ hχ

theorem bohr_sub (hx : x ∈ bohr S ρ) (hy : y ∈ bohr S σ) :
    x-y ∈ bohr S (ρ+σ) := by
  rw [sub_eq_add_neg]
  exact bohr_add hx (bohr_neg hy)

theorem bohr_nsmul (hx : x ∈ bohr S ρ) (n : ℕ) :
    n • x ∈ bohr S (n*ρ) := by
  induction n with
  | zero => simpa using (bohr_zero (G := G) (S := S) (le_refl (0:ℝ)))
  | succ n ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact bohr_add ih hx

theorem bohr_sum {I : Type} {a : I → G} (A : Finset I)
    (ha : ∀ i ∈ A, a i ∈ bohr S ρ) :
    ∑ i ∈ A, a i ∈ bohr S (A.card * ρ) := by
  induction A using Finset.induction_on with
  | empty => simpa using (bohr_zero (G := G) (S := S) (le_refl (0:ℝ)))
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,
      add_comm _ ρ]
    exact bohr_add (ha _ (Finset.mem_insert_self _ _)) (ih fun _ h =>
      ha _ (Finset.mem_insert_of_mem h))

theorem bohr_steps {I : Type} [Fintype I] {M : ℕ} {w : I → G} (a : I → Fin M)
    (hr : 0 ≤ ρ) (hw : ∀ i, w i ∈ bohr S ρ) :
    ∑ i, (a i).val • w i ∈ bohr S (Fintype.card I * (M*ρ)) := by
  refine bohr_sum Finset.univ fun i _ => bohr_mono ?_ (bohr_nsmul (hw i) (a i).val)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (a i).isLt.le) hr

end SarnakK.Hecke.CoordinateInverse.Derivative
