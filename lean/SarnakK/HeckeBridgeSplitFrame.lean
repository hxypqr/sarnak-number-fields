module

public import SarnakK.HeckeBridgeFormRows

/-!
# Linear directions and homogeneous sections for a filtered quotient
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

variable {I : Type} {D : ℕ → Type}

structure SplitFrame (I : Type) (D : ℕ → Type) where
  read : ∀ j, (I → ℝ) →ₗ[ℝ] (D j → ℝ)
  write : ∀ j, (D j → ℝ) →ₗ[ℝ] (I → ℝ)
  right : ∀ j x, read j (write j x) = x

namespace SplitFrame
variable [Fintype I] [∀ j, Fintype (D j)]
    (L : SplitFrame I D)

def records (e : Coordinates K) (s : ℕ) : Fields e s I →ₗ[ℝ] Rows e s D where
  toFun x := ⟨fun j t => L.read j (Fields.extract e s j I x t),by
    refine ⟨fun j a => Form.linear _ (Fields.form x j) a,?_⟩
    intro j hj
    dsimp only
    rw [Fields.vanish x hj]
    funext t
    simp⟩
  map_add' x y := by
    apply Subtype.ext
    funext j t
    change L.read j (Fields.extract e s j I (x+y) t) =
      L.read j (Fields.extract e s j I x t) + L.read j (Fields.extract e s j I y t)
    rw [map_add,Pi.add_apply,map_add]
  map_smul' c x := by
    apply Subtype.ext
    funext j t
    change L.read j (Fields.extract e s j I (c•x) t) = c • L.read j (Fields.extract e s j I x t)
    rw [map_smul,Pi.smul_apply,map_smul]

omit [Fintype I] in
theorem piece (x : Rows e s D) (j : ℕ) (a : I) :
    Form e j (fun t => L.write j (x.val j t) a) :=
  Form.linear _ (Rows.form x j) a

def realize (e : Coordinates K) (s : ℕ) : Rows e s D →ₗ[ℝ] Fields e s I where
  toFun x := ⟨fun t => ∑ j ∈ Finset.range (s+1), L.write j (x.val j t),by
    intro i
    simp only [Finset.sum_apply]
    exact Terms.Spans.sums _ fun j hj =>
      (L.piece x j i).1.raise (Nat.le_of_lt_succ (Finset.mem_range.mp hj))⟩
  map_add' x y := by
    apply Subtype.ext
    funext t
    simp only [Submodule.coe_add,Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' c x := by
    apply Subtype.ext
    funext t
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,map_smul,Finset.smul_sum,
      RingHom.id_apply]

omit [Fintype I] in
theorem read_realize (x : Rows e s D) (j : ℕ) (hj : j ≤ s) (t : 𝓞 K) :
    Fields.extract e s j I (L.realize e s x) t = L.write j (x.val j t) := by
  funext a
  change part s j (fun t => (∑ l ∈ Finset.range (s+1), L.write l (x.val l t)) a) t = _
  have h : (fun t => (∑ l ∈ Finset.range (s+1), L.write l (x.val l t)) a) =
      ∑ l ∈ Finset.range (s+1), fun t => L.write l (x.val l t) a := by
    funext v; simp only [Finset.sum_apply]
  rw [h,map_sum,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
  · rw [(L.piece x _ a).part hj,ite_eq_left rfl]
  intro l hl hn
  rw [(L.piece x _ a).part (Nat.le_of_lt_succ (Finset.mem_range.mp hl)),ite_eq_right hn]

theorem identity (x : Rows e s D) : L.records e s (L.realize e s x) = x := by
  apply Subtype.ext
  funext j
  rcases le_or_gt j s with hj|hj
  · funext t
    change L.read j (Fields.extract e s j I (L.realize e s x) t) = x.val j t
    rw [L.read_realize _ _ hj,L.right]
  exact (Rows.vanish _ _ hj).trans (Rows.vanish _ _ hj).symm

end SplitFrame
end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
