module

public import SarnakK.RealizeKLatticeProjection

/-!
# Lifting from a coordinate projection of a discrete subgroup
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
open scoped Classical BigOperators

variable {r : ℕ} {Λ : AddSubgroup (V r)} {b x : V r} {j : Fin r}

def projected (Λ : AddSubgroup (V r)) (b : V r) (j : Fin r) :=
  Λ.map (project b j).toAddMonoidHom

def remainder (b : V r) (j : Fin r) (x : V r) :=
  x - round (ratio b j x) • b

theorem remainder_mem (hb : Shortest Λ b) (j : Fin r) (hx : x ∈ Λ) :
    remainder b j x ∈ Λ := Λ.sub_mem hx (Λ.zsmul_mem hb.mem _)

theorem remainder_project (hj : b j ≠ 0) (x : V r) :
    project b j (remainder b j x) = project b j x := by
  rw [remainder,map_sub,map_zsmul,project_self hj,smul_zero,sub_zero]

theorem remainder_bound (hb : Shortest Λ b) (j : Fin r) (hx : x ∈ Λ) :
    ‖remainder b j x‖ ≤ 2*‖project b j x‖ := by
  by_cases hz : remainder b j x = 0
  · rw [hz,norm_zero]
    positivity
  have ha := hb.least _ (remainder_mem hb j hx) hz
  have he : remainder b j x = project b j x +
      (ratio b j x - (round (ratio b j x):ℝ)) • b := by
    rw [remainder,project_apply,sub_smul,Int.cast_smul_eq_zsmul]
    abel
  have h := norm_add_le (project b j x) ((ratio b j x - (round (ratio b j x):ℝ)) • b)
  rw [← he,norm_smul,Real.norm_eq_abs] at h
  linarith [mul_le_mul_of_nonneg_right (abs_sub_round (ratio b j x)) (norm_nonneg b)]

theorem lift_exists (hb : Shortest Λ b) (hj : b j ≠ 0) (hx : x ∈ projected Λ b j) :
    ∃ y ∈ Λ, project b j y = x ∧ ‖y‖ ≤ 2 * ‖x‖ := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨_,remainder_mem hb j hy,remainder_project hj _,remainder_bound hb j hy⟩

theorem LocFinite.project (hl : LocFinite Λ) (hb : Shortest Λ b) (hj : b j ≠ 0) :
    LocFinite (projected Λ b j) := by
  intro R
  refine ((hl (2*R)).image (Lattice.project b j)).subset ?_
  intro x hx
  obtain ⟨y,hy,hp,hq⟩ := lift_exists hb hj hx.1
  exact ⟨y,⟨hy,hq.trans (by gcongr; exact hx.2)⟩,hp⟩

theorem zero_project (hb : Shortest Λ b) (hj : b j ≠ 0) (hx : x ∈ Λ)
    (hp : project b j x = 0) :
    ∃ m : ℤ, ratio b j x = (m:ℝ) ∧ x = m • b := by
  have h := remainder_bound hb j hx
  rw [hp,norm_zero,mul_zero] at h
  have he := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  rw [remainder,sub_eq_zero] at he
  refine ⟨_,?_,he⟩
  conv_lhs => rw [he,map_zsmul,ratio_self hj]
  simp

end SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
