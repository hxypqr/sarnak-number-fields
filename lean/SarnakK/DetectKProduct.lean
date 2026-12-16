module

public import SarnakK.DetectKGen

/-!
# Ordered products of real generator flows

A prefix is uniquely determined by its first coordinates. Conversely,
the parameter of the next generator is obtained by subtraction.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
open NumberField Malcev Lifting
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M n : ℕ} (A : X.CentralData s M)
    {v w : X.I → ℝ}

local notation "r" => Fintype.card X.I
local notation "ord" => X.arrangement

def partialProduct (v : X.I → ℝ) : ℕ → X.G
  | 0 => 1
  | n+1 => if h : n < r then
      partialProduct v n * A.ray (X.arrangement.symm ⟨n,h⟩) (v (X.arrangement.symm ⟨n,h⟩))
    else partialProduct v n

theorem product_step (v : X.I → ℝ) (hn : n < r) :
    A.partialProduct v (n+1) =
      A.partialProduct v n * A.ray (X.arrangement.symm ⟨n,hn⟩) (v (X.arrangement.symm ⟨n,hn⟩)) := by
  rw [partialProduct,dite_eq_left hn]

theorem product_last (v : X.I → ℝ) (hn : n < r) :
    X.coord (A.partialProduct v (n+1)) (X.arrangement.symm ⟨n,hn⟩) =
    X.coord (A.partialProduct v n) (X.arrangement.symm ⟨n,hn⟩) + v (X.arrangement.symm ⟨n,hn⟩) := by
  rw [A.product_step v hn,A.ray_step _ le_rfl,Pi.single_eq_same]

theorem product_previous (v : X.I → ℝ) (hn : n < r) (j : X.I) (hj : (ord j).val < n) :
    X.coord (A.partialProduct v (n+1)) j = X.coord (A.partialProduct v n) j := by
  have h : ord j < ord (X.arrangement.symm ⟨n,hn⟩) := by rw [Equiv.apply_symm_apply]; exact hj
  rw [A.product_step v hn,A.ray_step _ h.le,Pi.single_eq_of_ne (fun he => h.ne (congrArg ord he)),
    add_zero]

theorem product_agree (hn : n ≤ r)
    (he : ∀ i, (ord i).val < n → v i = w i) :
    A.partialProduct v n = A.partialProduct w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (by omega) (fun i hi => he i (by omega))
    rw [A.product_step v hn,A.product_step w hn,h,
      he _ (by rw [Equiv.apply_symm_apply]; exact Nat.lt_succ_self _)]

theorem product_recover (hn : n ≤ r)
    (he : ∀ i, (ord i).val < n → X.coord (A.partialProduct v n) i =
      X.coord (A.partialProduct w n) i) :
    ∀ i, (ord i).val < n → v i = w i := by
  induction n with
  | zero => exact fun _ hi => (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    have h : ∀ i, (ord i).val < n → v i = w i := by
      apply ih (by omega)
      intro i hi
      rw [← A.product_previous v hn i hi,← A.product_previous w hn i hi]
      exact he i (by omega)
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|heq
    · exact h i hl
    have hi' : i = X.arrangement.symm ⟨n,hn⟩ := by
      apply X.arrangement.injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext heq
    have hx := he (X.arrangement.symm ⟨n,hn⟩) (by rw [Equiv.apply_symm_apply]; exact Nat.lt_succ_self _)
    rw [A.product_last v hn,A.product_last w hn,A.product_agree (by omega) h] at hx
    rw [hi']
    exact add_left_cancel hx

theorem product_mem (hg : X.ExactGrid) (hn : n ≤ r)
    (hv : ∀ i, ∃ z : ℤ, v i = z) : A.partialProduct v n ∈ X.lattice := by
  induction n with
  | zero => exact X.lattice.one_mem
  | succ n ih =>
    obtain ⟨z,hz⟩ := hv (X.arrangement.symm ⟨n,hn⟩)
    rw [A.product_step v hn,hz]
    exact X.lattice.mul_mem (ih (by omega)) (A.ray_int hg _ z)

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
