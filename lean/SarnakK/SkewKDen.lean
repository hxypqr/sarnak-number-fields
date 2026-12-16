module

public import SarnakK.SkewKForm
public import SarnakK.RealizeKPairBasis

/-!
# Clearing the triangular bracket with one bounded multiplier
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev PowerPath
open scoped Classical BigOperators

variable {p : Presentation} {M : Realization p} {s D : ℕ} {j : Fin p.dim}

namespace FirstBreak

open Matrix ColourMatrix

def entries (M : Realization p) (j : Fin p.dim) : Matrix (Fin p.dim × Fin p.dim) Unit ℚ :=
  Matrix.of fun t _ => entry M j t.1 t.2

theorem entries_size (h : NilSize M s D) (j : Fin p.dim) : MatrixSize D (entries M j) :=
  fun _ _ => ⟨entry_num h _ _ _,entry_den h _ _ _⟩

def mult (M : Realization p) (j : Fin p.dim) := columnDen (entries M j) ()

theorem mult_pos (M : Realization p) (j : Fin p.dim) : 0 < mult M j :=
  columnDen_pos _ _

theorem mult_le (h : NilSize M s D) (j : Fin p.dim) :
    mult M j ≤ D^(p.dim*p.dim) := by
  simpa [mult] using columnDen_le (entries_size h j) ()

theorem scaled_entry (h : NilSize M s D) (j i k : Fin p.dim) :
    ∃ z : ℤ, z.natAbs ≤ D^(p.dim*p.dim+1) ∧
      (z:ℝ) = (mult M j:ℝ) * algebraMap ℚ ℝ (entry M j i k) := by
  obtain ⟨z,hz,he⟩ := column_integer (entries_size h j) (i,k) ()
  refine ⟨z,by simpa using hz,?_⟩
  rw [he,mul_comm]
  rfl

theorem pad_column (j : Fin p.dim) (x : Fin j.val → ℤ) (i : Fin p.dim) :
    ∃ z : ℤ, pad j (column x) i = (z:ℝ) := by
  by_cases hi : i < j
  · exact ⟨x ⟨i.val,hi⟩,by simp [pad,hi,column]⟩
  · exact ⟨0,by simp [pad,hi]⟩

theorem scaled_integral (h : NilSize M s D) (j : Fin p.dim)
    (x y : Fin j.val → ℤ) :
    ∃ z : ℤ, (mult M j:ℝ)*pair M j (pad j (column x)) (pad j (column y)) = (z:ℝ) := by
  choose a _ ha using scaled_entry h j
  choose u hu using pad_column j x
  choose v hv using pad_column j y
  refine ⟨∑ i, ∑ k, a i k * u i * v k,?_⟩
  simp only [pair,Finset.mul_sum,Int.cast_sum,Int.cast_mul,ha,hu,hv,mul_assoc]

theorem pad_bound (j : Fin p.dim) (x : Space j.val) (i : Fin p.dim) :
    |pad j x i| ≤ ‖x‖ := by
  by_cases hi : i < j
  · simp only [pad,LinearMap.coe_mk,AddHom.coe_mk,dite_true,hi]
    exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ _)
  · simp [pad,hi]

theorem scaled_bound (h : NilSize M s D) (j : Fin p.dim) (x y : Space j.val) :
    |(mult M j:ℝ)*pair M j (pad j x) (pad j y)| ≤
      (p.dim:ℝ)*p.dim*(D:ℝ)^(p.dim*p.dim+1)*‖x‖*‖y‖ := by
  simp only [pair,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _i : Fin p.dim, ∑ _k : Fin p.dim, (D:ℝ)^(p.dim*p.dim+1)*‖x‖*‖y‖ := by
      refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs ..).trans ?_
      refine Finset.sum_le_sum fun k _ => ?_
      obtain ⟨z,hz,he⟩ := scaled_entry h j i k
      rw [← mul_assoc,← mul_assoc,← he,abs_mul,abs_mul]
      have h₀ : |(z:ℝ)| ≤ (D:ℝ)^(p.dim*p.dim+1) := by
        rw [← Int.cast_abs,← Int.natCast_natAbs]
        exact_mod_cast hz
      exact mul_le_mul (mul_le_mul h₀ (pad_bound j x i) (abs_nonneg _) (by positivity))
        (pad_bound j y k) (abs_nonneg _) (by positivity)
    _ = _ := by simp; ring

end FirstBreak
end SarnakK.PrimeTransfer.MarkWave.NilPair
