module

public import SarnakK.DetectKPowerLayers

/-! # Linearizing a normal filtration layer by differentiation of polynomial curves -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators


open Subgroup
open scoped commutatorElement

variable {G Y : Type} [Group G] [Group Y] {i j k n m : ℕ}

open Polynomial Interpolation
variable {I : Type} [Fintype I]


structure Scheme {G I : Type} [Group G] (C : Model G I) where
  F : Layers G
  V : ℕ → Submodule ℝ (I → ℝ)
  same : F.H 0 = F.H 1
  mem : ∀ i x, x ∈ F.H i ↔ C.log x ∈ V i


namespace Scheme
variable {C : Model G I} (S : Scheme C) {x y : G} {f : ℕ → G} {u v : I → ℝ}


omit [Fintype I] in
theorem exp_mem : C.log.symm v ∈ S.F.H i ↔ v ∈ S.V i := by
  rw [S.mem,Equiv.apply_symm_apply]

omit [Fintype I] in
theorem down : Antitone S.V := by
  intro i j hij v hv
  exact S.exp_mem.mp (S.F.down hij (S.exp_mem.mpr hv))

omit [Fintype I] in
theorem start (hx : x ∈ S.F.H i) : x ∈ S.F.H 1 := S.same ▸ S.F.start hx

theorem log_mul (hx : x ∈ S.F.H i) (hy : y ∈ S.F.H j) :
    C.log (x*y) - (C.log x + C.log y) ∈ S.V (i+j) := by
  rw [sub_eq_add_neg]
  exact C.trace_mem (C.mul (C.powers _) (C.inv (C.mul (C.powers x) (C.powers y))))
    (fun n => (S.mem _ _).mp (S.F.pow_comm hx hy n))

theorem log_congr (hx : x ∈ S.F.H i) (h : x*y⁻¹ ∈ S.F.H j) :
    C.log x - C.log y ∈ S.V j := by
  rw [sub_eq_add_neg]
  exact C.trace_mem (C.mul (C.powers x) (C.inv (C.powers y)))
    (fun n => (S.mem _ _).mp (S.F.diff_pow hx h n))

theorem congr_of_log (hx : x ∈ S.F.H i) (hy : y ∈ S.F.H k) (h : C.log x-C.log y ∈ S.V j) :
    x*y⁻¹ ∈ S.F.H j := by
  induction j with
  | zero => exact (S.F.H 0).mul_mem (S.F.start hx) ((S.F.H 0).inv_mem (S.F.start hy))
  | succ j ih =>
    have h' := S.log_mul (ih (S.down (Nat.le_succ j) h)) (S.start hy)
    rw [inv_mul_cancel_right] at h'
    rw [S.mem]
    convert (S.V _).sub_mem h h' using 1
    abel

theorem congr_iff (hx : x ∈ S.F.H i) (hy : y ∈ S.F.H k) (j : ℕ) :
    x*y⁻¹ ∈ S.F.H j ↔ C.log x-C.log y ∈ S.V j :=
  ⟨S.log_congr hx,S.congr_of_log hx hy⟩

theorem log_add (hx : x ∈ S.F.H i) (hy : y ∈ S.F.H j)
    {a : I → ℤ} (ha : S.V (i+j) ≤ LinearMap.ker (form a)) :
    C.char a (x*y) = C.char a x + C.char a y := by
  have h' := LinearMap.mem_ker.mp (ha (S.log_mul hx hy))
  rw [map_sub,map_add,sub_eq_zero] at h'
  exact h'

end Scheme
end SarnakK.PrimeTransfer.MarkWave.OneParameter
