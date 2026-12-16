module

public import SarnakK.DetectKDenom

/-!
# Equality of the chain and maximal-gauge descriptions of distance

The chain formula gives the triangle inequality by two infima.
Testing against distance to a fixed point proves maximality.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K} (X : PolynomialSpace e)

theorem length_triangle (x y z : X.G) : X.length x z ≤ X.length x y + X.length y z := by
  rw [← sub_le_iff_le_add]
  refine le_csInf ⟨_,Chain.single x y⟩ ?_
  intro c hc
  rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
  refine le_csInf ⟨_,Chain.single y z⟩ ?_
  intro d hd
  rw [sub_le_iff_le_add,add_comm]
  exact csInf_le ⟨0,fun _ he => Chain.nonneg he⟩ (Chain.join hc hd)

theorem length_self {s M : ℕ} (A : X.CentralData s M) (x : X.G) : X.length x x = 0 := by
  refine le_antisymm ((X.length_upper _ _).trans ?_) (X.length_nonneg _ _)
  rw [edge,mul_inv_cancel,A.law.zero,norm_zero,min_self]

theorem length_eq_gauge {s M : ℕ} (A : X.CentralData s M) (x y : X.G) :
    X.length x y = X.coordGauge.δ x y := by
  refine le_antisymm ?_ (X.gauge_le_length _ _)
  have ht : ∀ a b, |X.length a y - X.length b y| ≤ X.coordGauge.size (a*b⁻¹) := by
    intro a b
    refine le_trans ?_ ((X.length_upper a b).trans (min_le_left _ _))
    rw [abs_sub_le_iff]
    exact ⟨sub_le_iff_le_add.mpr (X.length_triangle _ _ _),
      sub_le_iff_le_add.mpr (by rw [length_symm X a b]; exact X.length_triangle b a y)⟩
  have hh := X.coordGauge.le_delta ⟨fun a => X.length a y,ht⟩ x y
  change |X.length x y - X.length y y| ≤ _ at hh
  rwa [X.length_self A,sub_zero,abs_of_nonneg (X.length_nonneg _ _)] at hh

theorem gauge_product (x y : X.G) :
    X.coordGauge.δ (x*y) 1 ≤ X.coordGauge.δ x 1 + X.coordGauge.δ y 1 := by
  refine (X.coordGauge.delta_triangle (x*y) y 1).trans (add_le_add ?_ le_rfl)
  simpa only [one_mul] using (X.coordGauge.right x 1 y).le

theorem gauge_power (x : X.G) (n : ℕ) :
    X.coordGauge.δ (x^n) 1 ≤ n * X.coordGauge.δ x 1 := by
  induction n with
  | zero => rw [pow_zero,X.coordGauge.delta_self,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (X.gauge_product _ _).trans (add_le_add ih le_rfl)

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
