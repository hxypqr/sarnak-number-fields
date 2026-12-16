module

public import SarnakK.RealizeKLatticeLift

/-!
# A controlled coordinate frame of a discrete subgroup

Every subgroup element admits integral coordinates obtained by fixed
real-linear functionals. The sum of the norms of all scaled generators
is at most 9^n times the original norm when n coordinates may be nonzero.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
open scoped Classical BigOperators

variable {r n d : ℕ} {Λ : AddSubgroup (V r)} {b x : V r} {j : Fin r}

structure Frame (Λ : AddSubgroup (V r)) (n : ℕ) where
  d : ℕ
  size : d ≤ n
  gen : Fin d → V r
  mem : ∀ i, gen i ∈ Λ
  coord : Fin d → V r →ₗ[ℝ] ℝ
  expand : ∀ x ∈ Λ, ∃ m : Fin d → ℤ,
    (∀ i, coord i x = (m i:ℝ)) ∧ x = ∑ i, m i • gen i ∧
      ∑ i, ‖m i • gen i‖ ≤ 9^n * ‖x‖

theorem trivial_frame (h : ¬ ∃ x ∈ Λ, x ≠ 0) (n : ℕ) : Nonempty (Frame Λ n) := by
  refine ⟨⟨0,Nat.zero_le _,Fin.elim0,fun i => Fin.elim0 i,Fin.elim0,?_⟩⟩
  intro x hx
  have he : x = 0 := of_not_not fun hn => h ⟨_,hx,hn⟩
  exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simp [he],by simp [he]⟩

def residual (p : V r →ₗ[ℝ] V r) (a : Fin d → V r →ₗ[ℝ] ℝ)
    (u : Fin d → V r) : V r →ₗ[ℝ] V r :=
  LinearMap.id - ∑ i, ((a i).comp p).smulRight (u i)

theorem residual_eval (p : V r →ₗ[ℝ] V r) (a : Fin d → V r →ₗ[ℝ] ℝ)
    (u : Fin d → V r) {m : Fin d → ℤ} (he : ∀ i, a i (p x) = (m i:ℝ)) :
    residual p a u x = x - ∑ i, m i • u i := by
  simp only [residual,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.sum_apply,
    LinearMap.smulRight_apply,LinearMap.comp_apply,he,Int.cast_smul_eq_zsmul]

theorem residual_mem {p : V r →ₗ[ℝ] V r} {a : Fin d → V r →ₗ[ℝ] ℝ}
    {u : Fin d → V r} {m : Fin d → ℤ} (hu : ∀ i, u i ∈ Λ)
    (hx : x ∈ Λ) (he : ∀ i, a i (p x) = (m i:ℝ)) : residual p a u x ∈ Λ := by
  rw [residual_eval _ _ _ he]
  exact Λ.sub_mem hx (Λ.sum_mem fun i _ => Λ.zsmul_mem (hu i) _)

theorem residual_zero {p : V r →ₗ[ℝ] V r} {a : Fin d → V r →ₗ[ℝ] ℝ}
    {u : Fin d → V r} {m : Fin d → ℤ} (he : ∀ i, a i (p x) = (m i:ℝ))
    (hx : p x = ∑ i, m i • p (u i)) : p (residual p a u x) = 0 := by
  rw [residual_eval _ _ _ he,map_sub,map_sum]
  simp only [map_zsmul,hx,sub_self]

theorem lift_cost {p : V r →ₗ[ℝ] V r} {u : Fin d → V r} {m : Fin d → ℤ}
    (hp : ‖p x‖ ≤ 2*‖x‖) (hu : ∀ i, ‖u i‖ ≤ 2*‖p (u i)‖)
    (hm : ∑ i, ‖m i • p (u i)‖ ≤ 9^n * ‖p x‖) :
    ‖x - ∑ i, m i • u i‖ + ∑ i, ‖m i • u i‖ ≤ 9^(n+1)*‖x‖ := by
  have hs : ∑ i, ‖m i • u i‖ ≤ 2 * ∑ i, ‖m i • p (u i)‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [int_norm,int_norm,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)
  have he := (norm_sub_le x (∑ i, m i • u i)).trans
    (add_le_add le_rfl (norm_sum_le _ _))
  have ha := mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ 9^n)
  have hb := le_mul_of_one_le_left (norm_nonneg x) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 9) (n:=n))
  rw [pow_succ]
  linarith

end SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
