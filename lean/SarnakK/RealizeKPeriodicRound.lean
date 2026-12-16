module

public import SarnakK.RealizeKPeriodicIsotropic

/-!
# Integral polarization of local quadratic phases

Rounding the polar matrix records a second family of horizontal
characters. The rounding error on a translated chart is controlled
by the displacement, uniformly in the original real coefficients.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
open _root_.SarnakK.Hecke.CoordinateInverse.Derivative.Lattice

variable {G : Type} [AddCommGroup G] [Fintype G] {r : ℕ}
  {χ : Fin r → AddChar G ℂ} {ρ : ℝ}
variable {Q : Form r} {t x : G} {v w : V r}


def dot (v w : V r) := ∑ i, v i * w i

def polar (Q : Form r) : Form r := Q + Q.flip

theorem polar_symm (Q : Form r) (v w : V r) : polar Q v w = polar Q w v := by
  simp [polar,add_comm]

theorem polar_identity (Q : Form r) (v w : V r) :
    Q (v+w) (v+w) = Q v v + Q w w + polar Q v w := by
  simp only [map_add,LinearMap.add_apply,polar,LinearMap.flip_apply]
  ring

def row (Q : Form r) (i j : Fin r) : ℤ := ⌊polar Q (axis i) (axis j)⌋

theorem row_symm (Q : Form r) (i j : Fin r) : row Q i j = row Q j i := by
  rw [row,row,polar_symm]

def vertical (χ : Fin r → AddChar G ℂ) (Q : Form r) : Fin r → AddChar G ℂ :=
  fun i => atChar χ (row Q i)

def carry (χ : Fin r → AddChar G ℂ) (Q : Form r) (t : G) (i : Fin r) : ℤ :=
  Classical.choose (phase_equal ((atChar_apply (χ := χ) (row Q i) t).symm.trans
    (angle_phase (vertical χ Q i) t).symm))

theorem carry_eq (χ : Fin r → AddChar G ℂ) (Q : Form r) (t : G) (i : Fin r) :
    pairInt (logs χ t) (row Q i) =
      logs (vertical χ Q) t i + (carry χ Q t i:ℝ) :=
  Classical.choose_spec (phase_equal ((atChar_apply (χ := χ) (row Q i) t).symm.trans
    (angle_phase (vertical χ Q i) t).symm))

theorem coord_le (v : V r) (j : Fin r) : |v j| ≤ ‖v‖ :=
  (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ j)

theorem sum_bound {g : Fin r → ℝ} {B : ℝ} (h : ∀ i, |g i| ≤ B) :
    |∑ i, g i| ≤ (r:ℝ)*B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem polar_round (Q : Form r) (v : V r) (i : Fin r) :
    |polar Q (axis i) v - pairInt v (row Q i)| ≤ (r:ℝ)*‖v‖ := by
  conv_lhs => arg 1; lhs; rw [by_axis v]
  simp only [pairInt,map_sum,map_smul,smul_eq_mul,← Finset.sum_sub_distrib]
  refine sum_bound fun j => ?_
  rw [← mul_sub,abs_mul]
  have h : |polar Q (axis i) (axis j) - (row Q i j:ℝ)| ≤ 1 :=
    (abs_of_nonneg (Int.fract_nonneg _)).le.trans (Int.fract_lt_one _).le
  exact (mul_le_of_le_one_right (abs_nonneg _) h).trans (coord_le _ _)

theorem dot_bound (v w : V r) : |dot v w| ≤ (r:ℝ)*(‖v‖*‖w‖) := by
  refine sum_bound fun j => ?_
  rw [abs_mul]
  exact mul_le_mul (coord_le v j) (coord_le w j) (abs_nonneg _) (norm_nonneg _)

theorem row_self_adjoint (Q : Form r) (v w : V r) :
    (∑ i, v i * pairInt w (row Q i)) = ∑ i, w i * pairInt v (row Q i) := by
  simp only [pairInt,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [row_symm Q j i]
    ring

theorem carry_skew (χ : Fin r → AddChar G ℂ) (Q : Form r) (t u : G) :
    pairInt (logs χ u) (carry χ Q t) - pairInt (logs χ t) (carry χ Q u) =
    dot (logs χ t) (logs (vertical χ Q) u) - dot (logs χ u) (logs (vertical χ Q) t) := by
  have h := row_self_adjoint Q (logs χ u) (logs χ t)
  simp only [carry_eq,mul_add,Finset.sum_add_distrib] at h
  unfold pairInt dot
  linarith

theorem polar_error (hχ : ‖logs χ t‖ ≤ ρ)
    (hQ : ‖logs (vertical χ Q) t‖ ≤ ρ) (hv : ‖v‖ ≤ 1) :
    |polar Q v (logs χ t) - pairInt v (carry χ Q t)| ≤ (r:ℝ)*((r:ℝ)*ρ+ρ) := by
  conv_lhs => arg 1; lhs; rw [by_axis v]
  simp only [pairInt,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    ← Finset.sum_sub_distrib]
  refine sum_bound fun i => ?_
  rw [← mul_sub,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ((coord_le v i).trans hv)).trans ?_
  have hp := (polar_round Q (logs χ t) i).trans (mul_le_mul_of_nonneg_left hχ
    (Nat.cast_nonneg r))
  rw [carry_eq] at hp
  have hn := (coord_le (logs (vertical χ Q) t) i).trans hQ
  rw [abs_le] at hp hn ⊢
  constructor <;> linarith

end SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
