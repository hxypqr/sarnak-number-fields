module

public import SarnakK.DetectKSmooth

/-!
# The ordered product and its inverse are smooth
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Hecke Lifting Topology
open scoped Classical BigOperators Manifold ContDiff

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}

variable {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M)

namespace CentralData

local notation "r" => Fintype.card X.I
local notation "ord" => X.arrangement

theorem product_zero (n : ℕ) (hn : n ≤ r) : A.partialProduct 0 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [A.product_step _ hn,ih (by omega),Pi.zero_apply,ray,A.flow_zero,mul_one]

theorem delta_product (i : X.I) (v w : X.I → ℝ)
    (h : ∀ j, (ord j).val < (ord i).val → v j = w j) (n : ℕ) (hn : n ≤ r)
    (hi : (ord i).val < n) :
    X.coord (A.partialProduct v n) i - X.coord (A.partialProduct w n) i = v i - w i := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he|he
    · rw [A.product_previous v hn i he,A.product_previous w hn i he]
      exact ih (by omega) he
    have hij : i = X.arrangement.symm ⟨n,hn⟩ := by
      apply X.arrangement.injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext he
    have ha := A.product_agree (n := n) (by omega) (v := v) (w := w)
      (fun j hj => h j (by omega))
    rw [hij,A.product_last v hn,A.product_last w hn,ha,add_sub_add_left_eq_sub]

variable (hg : X.ExactGrid)

def orderedChart := (A.chart hg).trans X.coord

theorem change_second :
    GradedChange (fun i => (ord i).val) (A.orderedChart hg) where
  zero := by
    change X.coord (A.partialProduct 0 r) = _
    rw [A.product_zero _ le_rfl,A.law.zero]
  delta i v w h := A.delta_product i v w h r le_rfl (ord i).isLt

theorem smooth_flow (x : X.G) : ContDiff ℝ ∞ (X.coord ∘ A.flow x) := by
  apply contDiff_pi.mpr
  intro i
  simp only [Function.comp_apply,A.flow_coord,Interpolation.eval_range (A.power_degree x i)]
  exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_id.pow j)

theorem smooth_product (n : ℕ) (hn : n ≤ r) :
    ContDiff ℝ ∞ (fun v : X.I → ℝ => X.coord (A.partialProduct v n)) := by
  induction n with
  | zero => simp only [partialProduct]; exact contDiff_const
  | succ n ih =>
    let i := X.arrangement.symm ⟨n,hn⟩
    simp only [A.product_step _ hn]
    exact A.smooth_mul (f := fun v => A.partialProduct v n)
      (g := fun v => A.ray i (v i)) (ih (by omega))
      ((A.smooth_flow (X.generator i)).comp (contDiff_apply ℝ _ i))

theorem smooth_ordered : ContDiff ℝ ∞ (A.orderedChart hg) :=
  A.smooth_product _ le_rfl

theorem smooth_ordered_inv : ContDiff ℝ ∞ (A.orderedChart hg).symm :=
  (A.change_second hg).smooth_inverse (A.smooth_ordered hg)

theorem chart_zero : A.chart hg 0 = 1 := A.product_zero _ le_rfl

def secondHomeo : letI := X.euclidean; (X.I → ℝ) ≃ₜ X.G :=
  letI := X.euclidean
  (show (X.I → ℝ) ≃ₜ (X.I → ℝ) from
    ⟨A.orderedChart hg,(A.smooth_ordered hg).continuous,
      (A.smooth_ordered_inv hg).continuous⟩).trans X.coordHomeo.symm

def firstHomeo : letI := X.euclidean; X.G ≃ₜ (X.I → ℝ) :=
  letI := X.euclidean
  X.coordHomeo.trans (show (X.I → ℝ) ≃ₜ (X.I → ℝ) from
    ⟨A.expChart,A.smooth_first.continuous,A.smooth_first_inv.continuous⟩)

theorem first_homeo_eq (x : X.G) : A.firstHomeo x = A.firstKind x := by
  change A.firstKind (X.coord.symm (X.coord x)) = _
  rw [Equiv.symm_apply_apply]

theorem second_homeo_eq (v : X.I → ℝ) : A.secondHomeo hg v = A.chart hg v := by
  change X.coord.symm (X.coord (A.chart hg v)) = _
  rw [Equiv.symm_apply_apply]

theorem second_homeo_inv (x : X.G) : letI := X.euclidean; (A.secondHomeo hg).symm x = (A.chart hg).symm x := by
  change (A.chart hg).symm (X.coord.symm (X.coord x)) = _
  rw [Equiv.symm_apply_apply]

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
