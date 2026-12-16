module

public import SarnakK.DetectKWeights
public import Mathlib.GroupTheory.Nilpotent

/-!
# The coordinate levels give a degree filtration

The commutator estimate uses an exact comparison in the quotient
by the first r+t levels. In particular the nilpotency class of the
ambient group is bounded by the given degree, independently of rank.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
open NumberField Malcev Subgroup
open scoped Classical BigOperators commutatorElement

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M) {r t : ℕ} {x y : X.G}

include A in
theorem one_starts (r : ℕ) : starts X.degree r (X.coord 1) := by
  rw [A.law.zero]
  exact fun _ _ => rfl

include A in
theorem mul_inv_starts (h : ∀ i, X.degree i < r → X.coord x i = X.coord y i) :
    starts X.degree r (X.coord (x*y⁻¹)) := by
  intro i hi
  rw [A.product_congr h (y := y⁻¹) (u := y⁻¹) (fun _ _ => rfl) i hi,
    mul_inv_cancel,A.law.zero,Pi.zero_apply]

def layer (r : ℕ) : Subgroup X.G where
  carrier := {x | starts X.degree r (X.coord x)}
  one_mem' := A.one_starts _
  mul_mem' := by
    intro x y hx hy i hi
    rw [A.product_add (r := r) (t := r) hx hy i (by omega),
      (show starts _ _ _ from hx) i hi,(show starts _ _ _ from hy) i hi,zero_add]
  inv_mem' := by
    intro x hx
    have h : ∀ i, X.degree i < r → X.coord 1 i = X.coord x i := fun i hi =>
      ((A.one_starts r) i hi).trans (((show starts _ _ _ from hx) i hi).symm)
    change starts X.degree r (X.coord x⁻¹)
    simpa only [one_mul] using A.mul_inv_starts h

theorem mem_layer : x ∈ A.layer r ↔ ∀ i, X.degree i < r → X.coord x i = 0 := Iff.rfl

theorem descending : Antitone A.layer := fun _ _ h _ hx =>
  A.mem_layer.mpr fun i hi => A.mem_layer.mp hx i (hi.trans_le h)

theorem layer_one : A.layer 1 = ⊤ := by
  apply top_unique
  intro x _
  exact A.mem_layer.mpr fun i hi => (not_lt_of_ge (show 1 ≤ X.degree i from A.positive i) hi).elim

theorem layer_zero : A.layer 0 = ⊤ := top_unique (A.layer_one ▸ A.descending (Nat.zero_le 1))

theorem layer_stop : A.layer (s+1) = ⊥ := by
  apply bot_unique
  intro x hx
  rw [Subgroup.mem_bot]
  apply X.coord.injective
  rw [A.law.zero]
  exact funext fun i => A.mem_layer.mp hx i (Nat.lt_succ_of_le (A.bound _))

theorem bracket (r t : ℕ) : ⁅A.layer r,A.layer t⁆ ≤ A.layer (r+t) := by
  apply commutator_le.mpr
  intro x hx y hy
  have h (i) (hi : X.degree i < r+t) : X.coord (x*y) i = X.coord (y*x) i := by
    rw [A.product_add (r := r) (t := t) hx hy i hi,
      A.product_add (r := t) (t := r) hy hx i (by omega),add_comm]
  rw [commutatorElement_def,mul_assoc (x*y),← mul_inv_rev]
  exact A.mul_inv_starts h

theorem lower_central (n : ℕ) :
    (⊤ : Subgroup X.G).lowerCentralSeries n ≤ A.layer (n+1) := by
  induction n with
  | zero => rw [A.layer_one]; exact le_top
  | succ n ih =>
    rw [lowerCentralSeries_succ]
    exact (commutator_mono ih (ge_of_eq A.layer_one)).trans (A.bracket (n+1) 1)

include A in
theorem lower_central_stop : (⊤ : Subgroup X.G).lowerCentralSeries s = ⊥ :=
  bot_unique ((A.lower_central s).trans_eq A.layer_stop)

include A in
theorem nilpotent : Group.IsNilpotent X.G :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨s,A.lower_central_stop⟩

theorem class_le : let _ := A.nilpotent; Group.nilpotencyClass X.G ≤ s := by
  let _ := A.nilpotent
  exact lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp A.lower_central_stop

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
