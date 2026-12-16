module

public import SarnakK.MixedKIncrement

/-!
# A nonzero column of the alternating form supplies a large normalized row
-/

@[expose] public section
noncomputable section
namespace SarnakK.MixedCentral
open scoped BigOperators Classical
open SimLift TwoStep ColourMatrix

variable {ι : Type} [Fintype ι] {r : ℕ}
local notation "U" => (Fin r → ℝ)
local notation "D" => (ι → ℝ)
local notation "G" => ((Fin r → ℝ) × ℝ)

def coordinates (f : D →ₗ[ℝ] ℝ) (j : ι) := f (Pi.basisFun ℝ ι j)

theorem coordinates_pair (f : D →ₗ[ℝ] ℝ) (x : D) : pair (coordinates f) x = f x := by
  conv_rhs => rw [← (Pi.basisFun ℝ ι).sum_repr x,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_eq_mul]
  exact mul_comm _ _

def verticalRow (L : SkewLaw r) (W : Fin r → D) (v : D) : U :=
  coordinates ((2:ℝ) • L.B (action W v))

def skewRow (L : SkewLaw r) (W : Fin r → D) (v : D) : D :=
  coordinates ((L.B (action W v)).comp (action W))

theorem vertical_pair (L : SkewLaw r) (W : Fin r → D) (v : D) (x : U) :
    pair (verticalRow L W v) x = 2*L.B (action W v) x :=
  coordinates_pair _ _

theorem skew_pair (L : SkewLaw r) (W : Fin r → D) (v x : D) :
    pair (skewRow L W v) x = L.B (action W v) (action W x) :=
  coordinates_pair _ _

theorem action_basis (W : Fin r → D) (j : ι) (i : Fin r) :
    action W (Pi.basisFun ℝ ι j) i = W i j := by
  change pair (W i) _ = _
  simp [pair,Pi.basisFun_apply,Pi.single_apply]

theorem basis_column (i : Fin r) : column (Pi.single i 1) = Pi.basisFun ℝ (Fin r) i := by
  ext j
  simp [column,Pi.basisFun_apply,Pi.single_apply]

theorem nonzero_column (L : SkewLaw r) (hL : L.B ≠ 0) :
    ∃ i : Fin r, form L.B (column (Pi.single i 1)) ≠ 0 := by
  by_contra! h
  apply hL
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [← coordinates_pair (L.B x)]
  have he : coordinates (L.B x) = 0 := by
    funext j
    have hx : form L.B (column (Pi.single j 1)) x = 0 := by
      rw [h j]; rfl
    rw [basis_column] at hx
    change 2 * L.B x (Pi.basisFun ℝ (Fin r) j) = 0 at hx
    exact (mul_eq_zero.mp hx).resolve_left (by norm_num)
  simp [he,pair]

theorem large_vertical {L : SkewLaw r} {W : Fin r → ι → ℝ} {N : ℕ}
    (hL : L.B ≠ 0) (hs : 2*L.scale ≤ (N:ℝ)+1) (hn : 0 < N)
    (hw : separated W N) :
    ∃ j : ι, (N:ℝ) < ‖verticalRow L W (Pi.basisFun ℝ ι j)‖ := by
  obtain ⟨i,hi⟩ := nonzero_column L hL
  obtain ⟨w,hw',he⟩ := L.integral_form (Pi.single i 1)
  have hne : w ≠ 0 := by
    intro hz
    apply hi
    apply LinearMap.ext
    intro x
    simp [he,hz]
  have hv := hw w hne (fun k => (hw' k).trans (by
    rw [basis_column,Pi.basisFun_apply,Pi.norm_single,norm_one,mul_one]
    exact hs))
  by_contra! hsmall
  have hu : ‖transposed W w‖ ≤ (N:ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
    intro j
    have h := he (action W (Pi.basisFun ℝ ι j))
    simp_rw [action_basis] at h
    have heq : transposed W w j = verticalRow L W (Pi.basisFun ℝ ι j) i := by
      unfold transposed
      rw [← h,basis_column]
      rfl
    rw [heq]
    exact (norm_le_pi_norm _ i).trans (hsmall j)
  linarith only [hv,hu,(Nat.cast_pos.mpr hn : 0 < (N:ℝ))]

end SarnakK.MixedCentral
