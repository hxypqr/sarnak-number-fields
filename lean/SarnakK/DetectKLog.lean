module

public import SarnakK.DetectKTriangular

/-!
# The logarithm and the adapted first-kind chart

Below grade d, equality is stable under arbitrary integral powers.
In grade d itself a coordinate difference at the n-th power is
exactly n times the original difference.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Lifting Interpolation
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M d : ℕ}

def logMap (X : PolynomialSpace e) (s : ℕ) (v : X.I → ℝ) := X.lieCoord s (X.coord.symm v)

namespace CentralData

variable (A : X.CentralData s M) {x y u v : X.G}

include A in
theorem product_delta (hx : ∀ j, X.degree j < d → X.coord x j = X.coord y j)
    (hu : ∀ j, X.degree j < d → X.coord u j = X.coord v j)
    (i : X.I) (hi : X.degree i = d) :
    X.coord (x*u) i - X.coord (y*v) i =
      (X.coord x i - X.coord y i) + (X.coord u i - X.coord v i) := by
  have ht := A.mul_inv_starts hx
  have hp : starts X.degree d (X.coord (v⁻¹*u)) := by
    intro j hj
    have he := A.product_congr (x := v⁻¹) (z := v⁻¹) (fun _ _ => rfl) hu j hj
    rwa [inv_mul_cancel,A.law.zero,Pi.zero_apply] at he
  have h₁ := A.product_add ht (A.starts_one y) i (by omega)
  have h₂ := A.product_add ht (A.starts_one (y*u)) i (by omega)
  have h₃ := A.product_add (A.starts_one v) hp i (by omega)
  have h₄ := A.product_add (A.starts_one (y*v)) hp i (by omega)
  rw [inv_mul_cancel_right] at h₁
  rw [← mul_assoc,inv_mul_cancel_right] at h₂
  rw [mul_inv_cancel_left] at h₃
  rw [mul_assoc,mul_inv_cancel_left] at h₄
  linarith only [h₁,h₂,h₃,h₄]

include A in
theorem powers_agree (hx : ∀ j, X.degree j < d → X.coord x j = X.coord y j)
    (n : ℕ) : ∀ j, X.degree j < d → X.coord (x^n) j = X.coord (y^n) j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact A.product_congr ih hx

include A in
theorem power_delta (i : X.I)
    (hx : ∀ j, X.degree j < X.degree i → X.coord x j = X.coord y j)
    (n : ℕ) :
    X.coord (x^n) i - X.coord (y^n) i = (X.coord x i - X.coord y i) * (n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,A.product_delta (A.powers_agree hx n) hx i rfl,
      ih,Nat.cast_succ,mul_add,mul_one]

include A in
theorem log_delta (i : X.I)
    (hx : ∀ j, X.degree j < X.degree i → X.coord x j = X.coord y j) :
    X.lieCoord s x i - X.lieCoord s y i = X.coord x i - X.coord y i := by
  have hs : 1 ≤ s := (A.positive i).trans_le (A.bound _)
  have hh := blend_moment hs 1 (X.coord x i - X.coord y i)
  rw [ite_eq_left rfl] at hh
  simp only [lieCoord,blend,← Finset.sum_sub_distrib,← sub_mul,A.power_delta i hx]
  simpa only [blend,pow_one] using hh

include A in
theorem change_log : GradedChange X.degree (X.logMap s) where
  zero := by
    rw [logMap,← A.law.zero,Equiv.symm_apply_apply]
    funext i
    simp [lieCoord,blend,A.law.zero]
  delta i a b h := by
    have he : ∀ j, X.degree j < X.degree i →
        X.coord (X.coord.symm a) j = X.coord (X.coord.symm b) j := by
      simpa only [Equiv.apply_symm_apply] using h
    simpa only [logMap,Equiv.apply_symm_apply] using A.log_delta i he

def logarithm : X.G ≃ (X.I → ℝ) :=
  X.coord.trans (Equiv.ofBijective (X.logMap s) (A.change_log.bijective A.bound))

theorem log_eq (x : X.G) : A.logarithm x = X.lieCoord s x := by
  change X.lieCoord s (X.coord.symm (X.coord x)) = _
  rw [Equiv.symm_apply_apply]

def firstKind : X.G ≃ (X.I → ℝ) := A.logarithm.trans A.firstEquiv.symm.toEquiv

theorem columns_first (x : X.G) : X.columns s (A.firstKind x) = X.lieCoord s x :=
  (A.firstEquiv.apply_symm_apply _).trans (A.log_eq _)

theorem adapted (d : ℕ) (x : X.G) :
    x ∈ A.layer d ↔ starts X.degree d (A.firstKind x) := by
  rw [← A.change_columns.level, A.columns_first]
  have hh := A.change_log.level d (X.coord x)
  rw [logMap,Equiv.symm_apply_apply] at hh
  exact hh.symm

theorem first_height {b : ℕ} {H : Subgroup X.G}
    (h : PlaneHeight b (Set.range fun x : ↥H => A.firstKind x.val)) :
    X.GeneratorHeight s b H := by
  refine ⟨_,h,?_⟩
  rw [← Set.range_comp]
  exact congrArg Set.range (funext fun x => (A.columns_first x.val).symm)

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
