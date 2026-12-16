module

public import SarnakK.PlaneKUnitProduct
public import SarnakK.RealizeKLatticeChart
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Centered real logarithms of characters

The chordal and logarithmic radii are comparable on the centered branch.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
open scoped Classical BigOperators
open Real

variable {G : Type} [AddCommGroup G] [Fintype G] {r : ℕ}

theorem phase_equal {x y : ℝ} (h : Torus.phase x = Torus.phase y) :
    ∃ k : ℤ, x = y + k := by
  have he : Circle.exp (2*π*x) = Circle.exp (2*π*y) := Subtype.ext h
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp he
  refine ⟨k,mul_left_cancel₀ (by positivity : 2*π ≠ 0) ?_⟩
  linarith

theorem phase_injective {x y : ℝ} (h : Torus.phase x = Torus.phase y)
    (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/4) : x = y := by
  obtain ⟨k,rfl⟩ := phase_equal h
  have ha : |(k:ℝ)| < 1 := by
    rw [abs_lt]
    rw [abs_le] at hx hy
    constructor <;> linarith
  have hb : |k| < (1:ℤ) := by exact_mod_cast ha
  have hk : k = 0 := by rw [abs_lt] at hb; omega
  simp [hk]

theorem phase_chord {x : ℝ} (hx : |x| ≤ 1/2) :
    4*|x| ≤ ‖Torus.phase x - 1‖ := by
  have h := Real.le_sin_mul (by positivity : 0 ≤ 2*|x|) (by linarith)
  rw [Torus.phase,Circle.coe_exp,mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [show 2*π*x/2 = π*x by ring]
  rcases le_total 0 x with hi|hi
  · rw [abs_of_nonneg hi,show π/2*(2*x) = π*x by ring] at h
    rw [abs_of_nonneg hi]
    linarith [le_abs_self (sin (π*x))]
  rw [abs_of_nonpos hi,show π/2*(2*(-x)) = -(π*x) by ring,Real.sin_neg] at h
  rw [abs_of_nonpos hi]
  linarith [neg_le_abs (sin (π*x))]

theorem angle_exists (χ : AddChar G ℂ) (x : G) :
    ∃ t : ℝ, |t| ≤ 1/2 ∧ Torus.phase t = χ x := by
  obtain ⟨t,ht⟩ := phase_surjective (χ.norm_apply x)
  refine ⟨t-round t,abs_sub_round t,?_⟩
  rw [← Torus.phase_periodic _ (round t),sub_add_cancel,ht]

def angle (χ : AddChar G ℂ) (x : G) : ℝ := (angle_exists χ x).choose

theorem angle_bound (χ : AddChar G ℂ) (x : G) : |angle χ x| ≤ 1/2 :=
  (angle_exists χ x).choose_spec.1

theorem angle_phase (χ : AddChar G ℂ) (x : G) : Torus.phase (angle χ x) = χ x :=
  (angle_exists χ x).choose_spec.2

theorem angle_carry (χ : AddChar G ℂ) (x y : G) :
    ∃ k : ℤ, angle χ (x+y) = angle χ x + angle χ y + k := by
  refine phase_equal ?_
  rw [Torus.phase_add,angle_phase,angle_phase,angle_phase,χ.map_add_eq_mul]

theorem angle_chord (χ : AddChar G ℂ) (x : G) : |angle χ x| ≤ ‖χ x - 1‖ := by
  have h := phase_chord (angle_bound χ x)
  rw [angle_phase] at h
  linarith [abs_nonneg (angle χ x)]

end SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
