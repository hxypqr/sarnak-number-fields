module

public import SarnakK.CharBridgePlaneBasis

/-! # The three column families defining the relative quotient -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Transport
open NumberField Filter Interpolation Malcev Hecke OrdinaryLaw
open scoped Classical BigOperators

namespace Plane
open Module

variable {I J : Type} [Fintype I] [Fintype J]
variable {w : I → ℕ} {v : J → ℕ} {m l : ℕ} {A : Matrix I J ℚ}

def column (A : Matrix I J ℚ) : I ⊕ J → I → ℝ :=
  Sum.elim (fun i => Pi.single i 1) (fun r i => (A i r : ℝ))

def pool (w : I → ℕ) (v : J → ℕ) (m l : ℕ) : Set (I ⊕ J) :=
  {u | Sum.elim (fun i => m ≤ w i) (fun r => l ≤ v r) u}

abbrev Slice (w : I → ℕ) (v : J → ℕ) (A : Matrix I J ℚ) (m l : ℕ) :=
  Adapted (column A) (pool w v (m+1) l) (pool w v m l) (pool w v 0 l)

omit [Fintype I] [Fintype J] in
theorem pool_anti {n : ℕ} (h : m ≤ n) : pool w v n l ⊆ pool w v m l := by
  rintro (i|r) h'
  · exact h.trans h'
  exact h'

omit [Fintype J] in
theorem slice_exists (w : I → ℕ) (v : J → ℕ) (A : Matrix I J ℚ) (m l : ℕ) :
    Nonempty (Slice w v A m l) := by
  refine adapted (pool_anti m.le_succ) (pool_anti (Nat.zero_le m)) ?_
  rw [← (Pi.basisFun ℝ I).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  refine ⟨Sum.inl i,Nat.zero_le _,?_⟩
  rw [Pi.basisFun_apply]
  rfl

namespace Slice

variable (L : Slice w v A m l)

def Free (i : I) : Prop :=
  l ≤ m ∧ w i = m ∧ Sum.inl i ∈ L.indices

abbrev Axis := {i : I // L.Free i}

def mark (i : L.Axis) : L.indices := ⟨Sum.inl i.val,i.property.2.2⟩

def read : (I → ℝ) →ₗ[ℝ] (L.Axis → ℝ) :=
  LinearMap.pi fun i => L.basis.coord (L.mark i)

def write : (L.Axis → ℝ) →ₗ[ℝ] (I → ℝ) :=
  LinearMap.pi fun i => if h : L.Free i then LinearMap.proj ⟨i,h⟩ else 0

omit [Fintype I] [Fintype J] in
theorem write_apply (x : L.Axis → ℝ) (i : I) :
    L.write x i = if h : L.Free i then x ⟨i,h⟩ else 0 := by
  by_cases h : L.Free i <;> simp [write,h]

omit [Fintype I] [Fintype J] in
theorem write_free (x : L.Axis → ℝ) (i : L.Axis) :
    L.write x i.val = x i := by rw [write_apply,dite_eq_left i.property]

omit [Fintype J] in
theorem write_expand (x : L.Axis → ℝ) :
    L.write x = ∑ i, x i • L.basis (L.mark i) := by
  funext a
  rw [write_apply,Finset.sum_apply]
  by_cases h : L.Free a
  · rw [dite_eq_left h,Fintype.sum_eq_single (⟨a,h⟩ : L.Axis)]
    · simp [L.value,mark,column]
    intro i hi
    have hn : a ≠ i.val := fun he => hi (Subtype.ext he.symm)
    simp [L.value,mark,column,hn]
  rw [dite_eq_right h]
  symm
  refine Finset.sum_eq_zero fun i _ => ?_
  have hn : a ≠ i.val := fun he => h (he.symm ▸ i.property)
  simp [L.value,mark,column,hn]

omit [Fintype J] in
theorem right (x : L.Axis → ℝ) : L.read (L.write x) = x := by
  funext i
  change L.basis.coord (L.mark i) (L.write x) = x i
  rw [write_expand,map_sum,Fintype.sum_eq_single i]
  · simp [Basis.coord_apply]
  intro a h
  have hn : L.mark i ≠ L.mark a := fun he =>
    h (Subtype.ext (Sum.inl.inj (congrArg Subtype.val he.symm)))
  simp [Basis.coord_apply,hn]

end Slice

end Plane
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport