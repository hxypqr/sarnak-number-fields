module

public import SarnakK.KaiKResidueWallMass
public import SarnakK.KaiKResidueCell

/-!
# Enclosing the sharp translated cell between smooth weights
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan.Residue
open NumberField Filter PrimeTransfer OrdinaryLaw Hecke MeasureTheory ColourMatrix Frequency
open scoped Classical BigOperators ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "R" => 𝓞 K
local notation "V" => mixedEmbedding.mixedSpace K
local notation "J" => Fin (Module.finrank ℚ K)
local notation "Λ" => mixedEmbedding.integerLattice K
local notation "T" => Fin (Module.finrank ℚ K) → ℝ

variable {F : mixedEmbedding.mixedSpace K →L[ℝ] (Fin (Module.finrank ℚ K) → ℝ)}
  {e : Coordinates K} {u : (𝓞 K)ˣ} {a : Fin (Module.finrank ℚ K) → ℝ}
  {x : mixedEmbedding.mixedSpace K} {D b h : ℝ}

variable {l q : ℕ} {z y : 𝓞 K} {Q : ℝ}

def cellWalls (e : Coordinates K) (F : V →L[ℝ] (J → ℝ)) (Q : ℝ) (z : R) (l : ℕ)
    (D b : ℝ) : Walls K := walls F (Q⁻¹ • rawTime e z) (l/Q) D b

theorem at_cell (hF : ∀ x, F (arch K (x*u.val)) = rawTime e x)
    (hQ : 0 < Q) (x : R) (i : J) :
    (cellWalls e F Q z l D b).B (Q⁻¹ • arch K (x*u.val)) i -
      (cellWalls e F Q z l D b).a i = (rawTime e x i - rawTime e z i)/(l:ℝ) := by
  rw [cellWalls,walls_diff,map_smul,hF]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [← mul_sub,← div_eq_inv_mul,div_div_div_cancel_right₀ hQ.ne']

theorem below_cell (hF : ∀ x, F (arch K (x*u.val)) = rawTime e x)
    (hQ : 0 < Q) (hl : 0 < l) (hD : 0 < D) (x : R)
    (hx : (cellWalls e F Q z l D 0).mask (Q⁻¹ • arch K (x*u.val)) ≠ 0) :
    x ∈ cell e z l := by
  refine (cell_coords hl).mpr fun i => ?_
  have hh := Walls.outer (w := cellWalls e F Q z l D 0) hD hx i
  rw [at_cell hF hQ x i] at hh
  simp only [cellWalls,walls,neg_zero,zero_div,add_zero] at hh
  exact ⟨hh.1.le,hh.2⟩

theorem above_cell (hF : ∀ x, F (arch K (x*u.val)) = rawTime e x)
    (hQ : 0 < Q) (hl : 0 < l) (hD : 0 < D) (x : R)
    (hx : x ∈ cell e z l) :
    (cellWalls e F Q z l D 1).mask (Q⁻¹ • arch K (x*u.val)) = 1 := by
  refine Walls.inner hD fun i => ?_
  rw [at_cell hF hQ x i]
  simp only [cellWalls,walls,sub_self,zero_div,sub_zero]
  have hi := (cell_coords hl).mp hx i
  exact ⟨hi.1,hi.2.le⟩

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
