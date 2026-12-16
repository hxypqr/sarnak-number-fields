module

public import SarnakK.HeckeBridgeHomogeneous

/-!
# Linear combinations of homogeneous forms and their coordinate projections
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Transport
open Interpolation Malcev Hecke OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {s i h j N W q T C B Y u : ℕ} {ρ : ℝ} {P : Finset (𝓞 K)}
    {A : Type} [AddCommGroup A]

variable {I D : Type} [Fintype I] [Fintype D]
    {f g : 𝓞 K → ℝ} {l : ℕ}

theorem Form.zero (e : Coordinates K) (j : ℕ) : Form e j 0 :=
  ⟨Terms.monomial_constant e j 0,by simp⟩

theorem Form.plus (hf : Form e j f) (hg : Form e j g) : Form e j (f+g) :=
  ⟨hf.1.plus hg.1,fun t n => by simp only [Pi.add_apply,hf.2,hg.2,mul_add]⟩

theorem Form.smul (hf : Form e j f) (c : ℝ) : Form e j (c • f) :=
  ⟨hf.1.scalar c,fun t n => by
    simp only [Pi.smul_apply,smul_eq_mul,hf.2]
    ring⟩

theorem Form.sum {L : Type} (u : Finset L) {p : L → 𝓞 K → ℝ}
    (h : ∀ i ∈ u, Form e j (p i)) : Form e j (∑ i ∈ u, p i) := by
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Form.zero e j
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).plus
      (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

omit [Fintype D] in
theorem linear_sum (L : (I → ℝ) →ₗ[ℝ] D → ℝ) (x : I → ℝ) (a : D) :
    L x a = ∑ i, x i * L (Pi.single i 1) a := by
  have h : x = ∑ i, x i • Pi.single i (1:ℝ) := by
    funext b
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [h]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

omit [Fintype D] in
theorem Form.linear (L : (I → ℝ) →ₗ[ℝ] D → ℝ) {x : 𝓞 K → I → ℝ}
    (hx : ∀ i, Form e j (fun t => x t i)) (a : D) :
    Form e j (fun t => L (x t) a) := by
  have h : (fun t => L (x t) a) = ∑ i, L (Pi.single i 1) a • (fun t => x t i) := by
    funext t
    rw [linear_sum L]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h]
  exact Form.sum _ fun i _ => (hx i).smul _

def Fields (e : Coordinates K) (s : ℕ) (I : Type) : Submodule ℝ (𝓞 K → I → ℝ) where
  carrier := {x | ∀ i, (Terms.monomials e s).Spans (fun t => x t i)}
  zero_mem' := fun _ => Terms.monomial_constant e s 0
  add_mem' := fun hx hy i => (hx i).plus (hy i)
  smul_mem' := fun c _ hx i => (hx i).scalar c

namespace Fields
variable (x : Fields e s I)

omit [Fintype I] in
theorem polynomial (a : I) : (Terms.monomials e s).Spans (fun t => x.val t a) :=
  x.property a

def extract (e : Coordinates K) (s j : ℕ) (I : Type) :
    Fields e s I →ₗ[ℝ] (𝓞 K → I → ℝ) where
  toFun x t i := part s j (fun v => x.val v i) t
  map_add' x y := by
    funext t i
    exact congrFun (map_add (part s j) (fun v => x.val v i) (fun v => y.val v i)) t
  map_smul' c x := by
    funext t i
    exact congrFun (map_smul (part s j) c (fun v => x.val v i)) t

omit [Fintype I] in
theorem form (j : ℕ) (a : I) : Form e j (fun t => extract e s j I x t a) :=
  part_form (polynomial x a) j

omit [Fintype I] in
theorem vanish (h : s < j) : extract e s j I x = 0 := by
  funext t i
  exact congrFun (part_vanish (polynomial x i) le_rfl h) t

omit [Fintype I] in
theorem sum : ∑ j ∈ Finset.range (s+1), extract e s j I x = x.val := by
  funext t i
  have h := congrFun (parts_recover (polynomial x i)) t
  rw [Finset.sum_apply] at h
  rw [Finset.sum_apply,Finset.sum_apply]
  exact h

end Fields
end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
