module

public import SarnakK.DetectKPaths
public import SarnakK.DetectKRecover

/-!
# A triangular formula for recovering an ordinary difference

In grade d, the difference between a product and its right factor
uses that factor only in grades strictly below d. The left factor
is needed through grade d itself.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Malcev.Terms
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M k r d : ℕ} {g : 𝓞 K → X.G}

def cut (X : PolynomialSpace e) (r : ℕ) (x : X.G) :=
  X.coord.symm fun i => if X.degree i < r then X.coord x i else 0

theorem cut_eq (X : PolynomialSpace e) (r : ℕ) (x : X.G) (i : X.I) (hi : X.degree i < r) :
    X.coord (X.cut r x) i = X.coord x i := by rw [cut,Equiv.apply_symm_apply,ite_eq_left hi]

theorem fall_cut
    (h : ∀ i, X.degree i < r → DegreeDrop e (X.degree i) k (fun x => X.coord (g x) i)) :
    X.fall k (fun x => X.cut r (g x)) := by
  intro i
  by_cases hi : X.degree i < r
  · simp only [cut_eq X r _ i hi]
    exact h i hi
  simp only [cut,Equiv.apply_symm_apply,ite_eq_right hi]
  exact DegreeDrop.zero _ _ _

namespace CentralData

variable (A : X.CentralData s M)

include A in
theorem tail_starts (x : X.G) (d : ℕ) : starts X.degree d (X.coord ((X.cut d x)⁻¹*x)) := by
  intro i hi
  have hh := A.product_congr (r := d) (x := (X.cut d x)⁻¹) (z := (X.cut d x)⁻¹)
    (fun _ _ => rfl) (X.cut_eq d x) i hi
  rwa [inv_mul_cancel,A.law.zero,Pi.zero_apply,eq_comm] at hh

include A in
theorem starts_one (x : X.G) : starts X.degree 1 (X.coord x) :=
  A.mem_layer.mp (by rw [A.layer_one]; exact Subgroup.mem_top _)

include A in
theorem subtract_right (u x : X.G) (i : X.I) :
    X.coord (X.cut (X.degree i+1) u * X.cut (X.degree i) x) i -
      X.coord (X.cut (X.degree i) x) i = X.coord (u*x) i - X.coord x i := by
  let d := X.degree i
  let v := X.cut d x
  let z := v⁻¹*x
  have hz : starts X.degree d (X.coord z) := A.tail_starts _ _
  have hvz : v*z = x := mul_inv_cancel_left _ _
  have hi : X.degree i < 1+d := by unfold d; omega
  have hu := A.product_add (A.starts_one (u*v)) hz i hi
  have hx := A.product_add (A.starts_one v) hz i hi
  rw [mul_assoc,hvz] at hu
  rw [hvz] at hx
  have he := A.product_congr (X.cut_eq (X.degree i+1) u)
    (y := v) (u := v) (fun _ _ => rfl) i (Nat.lt_succ_self _)
  rw [he,hu,hx,add_sub_add_right_eq_sub]

def FromLayer (A : X.CentralData s M) (k : ℕ) (g : 𝓞 K → X.G) :=
  ∀ l : List (𝓞 K), ∀ t, X.iterate g l t ∈ A.layer (k+l.length)

variable {A}

theorem FromLayer.value (h : A.FromLayer k g) (x : 𝓞 K) : g x ∈ A.layer k :=
  h [] x

theorem FromLayer.diff (h : A.FromLayer k g) (a : 𝓞 K) :
    A.FromLayer (k+1) (X.diff a g) := by
  intro l t
  have he : X.iterate g (l ++ [a]) = X.iterate (X.diff a g) l := by
    induction l with
    | nil => rfl
    | cons b l ih => simp only [List.cons_append,iterate,ih]
  have hh := h (l ++ [a]) t
  rwa [he,List.length_append,List.length_singleton,← Nat.add_assoc,
    Nat.add_right_comm k] at hh

theorem FromLayer.equal (h : A.FromLayer k g) (i : X.I) (hi : X.degree i = k) :
    DegreeDrop e (X.degree i) k (fun x => X.coord (g x) i) := by
  refine ⟨?_,fun ht => by omega⟩
  rw [hi,Nat.sub_self]
  apply recover_constant
  intro a x
  have hu : starts X.degree (k+1) (X.coord (X.diff a g x)) := (h.diff a).value x
  have hh := A.product_add hu (A.starts_one (g x)) i (by omega)
  rw [hu i (by omega),zero_add,PolynomialSpace.diff,inv_mul_cancel_right] at hh
  exact sub_eq_zero.mpr hh

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
