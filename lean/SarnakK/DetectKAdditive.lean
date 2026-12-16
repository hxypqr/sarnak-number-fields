module

public import SarnakK.DetectKCommuting

/-! # The lattice chart of a commutative filtered group -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic
open MeasureTheory AddCircle Vertical
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L B P r : ℕ} (A : X.CentralData s M)
local notation "dK" => Module.finrank ℚ K
local notation "𝕋" => AddCircle (1:ℝ)

variable (hc : ∀ x y : X.G, Commute x y)

include hc


theorem first_product (v : X.I → ℝ) (n : ℕ) (hn : n ≤ Fintype.card X.I) (i : X.I) :
    A.firstKind (A.partialProduct v n) i = if (X.arrangement i).val < n then v i else 0 := by
  induction n with
  | zero => simp [partialProduct,A.first_zero]
  | succ n ih =>
    rw [A.product_step v hn,A.first_commute (hc _ _),Pi.add_apply,A.first_ray,ih (by omega)]
    let j := X.arrangement.symm ⟨n,hn⟩
    have hj : (X.arrangement j).val = n := congrArg Fin.val (X.arrangement.apply_symm_apply _)
    by_cases h : i = j
    · subst i
      change (if (X.arrangement j).val < n then v j else 0) + (Pi.single j (v j) : X.I → ℝ) j = _
      rw [hj,Pi.single_eq_same,ite_eq_right (lt_irrefl _),ite_eq_left (Nat.lt_succ_self _),zero_add]
    have he : (X.arrangement i).val ≠ n :=
      fun he => h (X.arrangement.injective (Fin.ext (he.trans hj.symm)))
    rw [Pi.single_eq_of_ne h,add_zero]
    exact if_congr (by omega) rfl rfl

theorem first_chart (hg : X.ExactGrid) (v : X.I → ℝ) : A.firstKind (A.chart hg v) = v :=
  funext fun i => (A.first_product hc v _ le_rfl i).trans (ite_eq_left (X.arrangement i).isLt)

theorem second_first (hg : X.ExactGrid) (x : X.G) : (A.chart hg).symm x = A.firstKind x := by
  have h := A.first_chart hc hg ((A.chart hg).symm x)
  rwa [Equiv.apply_symm_apply,eq_comm] at h

theorem first_sub (x y : X.G) : A.firstKind (x*y⁻¹) = A.firstKind x - A.firstKind y := by
  rw [A.first_commute (hc _ _),A.first_inv,sub_eq_add_neg]

theorem chart_plus (hg : X.ExactGrid) (v w : X.I → ℝ) :
    A.chart hg (v+w) = A.chart hg v * A.chart hg w := by
  apply A.firstKind.injective
  rw [A.first_commute (hc _ _),A.first_chart hc,A.first_chart hc,A.first_chart hc]

theorem chart_axis (hg : X.ExactGrid) (t : ℝ) : A.chart hg (Pi.single A.j t) = A.Z.z t := by
  apply A.firstKind.injective
  rw [A.first_chart hc,A.first_axis]

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
