module

public import SarnakK.DetectKNewton

/-! # Additive differences of logarithms of polynomial paths -/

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

namespace Scheme
variable {C : Model G I} (S : Scheme C) {x y : G} {f : ℕ → G} {u v : I → ℝ}

variable {a : I → ℤ}


omit [Fintype I] in
theorem derive_trace (C : Model G I) (f : ℕ → G) (i n : ℕ) :
    C.trace (fun m => Layers.derive (f^m) i n)
      ((fwdDiff 1)^[i] (C.log ∘ f) n) := by
  induction i generalizing n with
  | zero =>
    simp only [Layers.derive,Function.iterate_zero,Function.id_def,Function.comp_apply,Pi.pow_apply]
    exact C.powers _
  | succ i ih =>
    simp only [Layers.derive,Layers.delta,Layers.shift,Pi.mul_apply,Pi.inv_apply,
      Function.iterate_succ_apply',fwdDiff,sub_eq_add_neg]
    exact C.mul (ih (n+1)) (C.inv (ih n))

theorem log_difference (hf : f ∈ S.F.poly.H j) (i n : ℕ) :
    (fwdDiff 1)^[i] (C.log ∘ f) n ∈ S.V (j+i) :=
  C.trace_mem (derive_trace C f i n) (fun m => (S.mem _ _).mp
    (Layers.criterion.mp ((S.F.poly.H j).pow_mem hf m) i n))

omit [Fintype I] in
theorem difference_row (c : (I → ℝ) →ₗ[ℝ] ℝ) (v : ℕ → I → ℝ) (i n : ℕ) :
    (fwdDiff 1)^[i] (c ∘ v) n = c ((fwdDiff 1)^[i] v n) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    simp only [Function.iterate_succ_apply',fwdDiff,ih,map_sub]

theorem char_poly (hf : f ∈ S.F.poly.H 0) {d : ℕ}
    (hz : S.V (d+1) ≤ LinearMap.ker (form a)) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ n : ℕ, C.char a (f n) = p.eval (n:ℝ) := by
  apply reconstruct
  intro i hi
  funext n
  change (fwdDiff 1)^[i] (form a ∘ (C.log ∘ f)) n = 0
  rw [difference_row]
  exact hz (S.down (show d+1 ≤ 0+i by omega) (S.log_difference hf i n))

end Scheme
end SarnakK.PrimeTransfer.MarkWave.OneParameter
