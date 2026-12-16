module

public import SarnakK.RealizeKSkewTests

/-!
# A Lipschitz cutoff in chordal Bohr coordinates

The cutoff has support in radius 1/8 and is at least one half on
radius 1/16. It controls translation errors without requiring a
regular Bohr radius.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] {S : Finset (AddChar G ℂ)}
  {x h : G} {ρ : ℝ}

def chords (S : Finset (AddChar G ℂ)) (x : G) : S → ℂ := fun χ => χ.val x - 1

theorem chords_le (hr : 0 ≤ ρ) : ‖chords S x‖ ≤ ρ ↔ x ∈ bohr S ρ := by
  rw [pi_norm_le_iff_of_nonneg hr]
  exact ⟨fun h χ hχ => h ⟨χ,hχ⟩,fun h χ => h χ.val χ.property⟩

def cutoff (S : Finset (AddChar G ℂ)) (x : G) : ℝ := max 0 (1 - 8*‖chords S x‖)

theorem cutoff_nonneg (S : Finset (AddChar G ℂ)) (x : G) : 0 ≤ cutoff S x :=
  le_max_left _ _

theorem cutoff_le (S : Finset (AddChar G ℂ)) (x : G) : cutoff S x ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

theorem cutoff_support (hx : cutoff S x ≠ 0) : x ∈ bohr S (1/8) := by
  rw [← chords_le (by norm_num)]
  by_contra! h
  exact hx (max_eq_left (by linarith))

theorem cutoff_inner (hx : x ∈ bohr S (1/16)) : 1/2 ≤ cutoff S x := by
  rw [← chords_le (by norm_num)] at hx
  exact le_trans (by linarith : 1/2 ≤ 1 - 8*‖chords S x‖) (le_max_right _ _)

theorem cutoff_change [Fintype G] (hr : 0 ≤ ρ) (hh : h ∈ bohr S ρ) (x : G) :
    |cutoff S (x+h) - cutoff S x| ≤ 8*ρ := by
  have hch : ‖chords S (x+h) - chords S x‖ ≤ ρ := by
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro χ
    change ‖(χ.val (x+h) - 1) - (χ.val x - 1)‖ ≤ ρ
    rw [sub_sub_sub_cancel_right,AddChar.map_add_eq_mul,← mul_sub_one,norm_mul,
      AddChar.norm_apply,one_mul]
    exact hh _ χ.property
  have hdiff := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans hch))
  unfold cutoff
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    refine max_le (by positivity) ?_
    linarith [le_max_right (0:ℝ) (1 - 8*‖chords S (x+h)‖)]
  rw [sub_le_iff_le_add]
  refine max_le (by positivity) ?_
  linarith [le_max_right (0:ℝ) (1 - 8*‖chords S x‖)]

end SarnakK.Hecke.CoordinateInverse.Derivative
