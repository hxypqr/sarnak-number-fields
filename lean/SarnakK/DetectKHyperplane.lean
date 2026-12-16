module

public import SarnakK.DetectKProfile

/-!
# An explicit integral spanning set of a resonant hyperplane
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Periodic
open NumberField Malcev Hecke Lifting Interpolation PolynomialSpace
open MeasureTheory AddCircle Vertical
open scoped Classical BigOperators

local notation "𝕋" => AddCircle (1:ℝ)
local notation "μ" => @haarAddCircle 1 inferInstance

variable {I : Type} [Fintype I] {M : ℕ} {f : (I → ℝ) → ℂ}

def tangentVector (k : I → ℤ) (j i : I) : I → ℝ :=
  Pi.single i (k j:ℝ) - Pi.single j (k i:ℝ)

theorem tangent_mem (k : I → ℤ) (j i : I) : form k (tangentVector k j i) = 0 := by
  rw [tangentVector,map_sub,form_single,form_single,mul_comm,sub_self]

theorem tangent_span (k : I → ℤ) (j : I) (hj : k j ≠ 0) (x : I → ℝ) :
    form k x = 0 ↔ x ∈ Submodule.span ℝ (Set.range (tangentVector k j)) := by
  constructor
  · intro hx
    have he : (∑ i, x i • tangentVector k j i) = (k j:ℝ) • x := by
      funext l
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tangentVector,Pi.sub_apply,
        mul_sub,Finset.sum_sub_distrib]
      have h₁ : (∑ i, x i * (Pi.single i (k j:ℝ) : I → ℝ) l) = (k j:ℝ)*x l := by
        rw [Finset.sum_eq_single l,Pi.single_eq_same,mul_comm]
        · intro i _ hil
          rw [Pi.single_eq_of_ne hil.symm,mul_zero]
        simp
      have h₂ : (∑ i, x i * (Pi.single j (k i:ℝ) : I → ℝ) l) = 0 := by
        by_cases h : l = j
        · simp only [h,Pi.single_eq_same]
          change (∑ i, (k i:ℝ)*x i) = 0 at hx
          simpa only [mul_comm] using hx
        simp [Pi.single_eq_of_ne h]
      rw [h₁,h₂,sub_zero]
    let S := Submodule.span ℝ (Set.range (tangentVector k j))
    have hs : (k j:ℝ) • x ∈ S := by
      rw [← he]
      exact Submodule.sum_mem S fun i _ => Submodule.smul_mem S _
        (Submodule.subset_span ⟨i,rfl⟩)
    simpa only [inv_smul_smul₀ (Int.cast_ne_zero.mpr hj : (k j:ℝ) ≠ 0)] using
      S.smul_mem (k j:ℝ)⁻¹ hs
  intro hx
  exact (show Submodule.span ℝ (Set.range (tangentVector k j)) ≤ LinearMap.ker (form k) from
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact tangent_mem k j i)) hx

omit [Fintype I] in
theorem single_integer {n : ℤ} (hn : n.natAbs ≤ M) (hm : 0 < M) (i l : I) :
    SmallRat M ((Pi.single i (n:ℝ) : I → ℝ) l) := by
  rw [Pi.single_apply]
  split
  · exact ⟨n,1,Nat.one_pos,hn,hm,by simp⟩
  exact SmallRat.zero.mono hm

theorem form_plane {k : I → ℤ} {j : I} (hj : k j ≠ 0) (hm : 0 < M)
    (hk : ∀ i, (k i).natAbs ≤ M) :
    PlaneHeight (2*(M*M)) {x | form k x = 0} := by
  refine ⟨Set.range (tangentVector k j),Set.ext (tangent_span k j hj),?_⟩
  rintro _ ⟨i,rfl⟩ l
  rw [tangentVector,Pi.sub_apply,sub_eq_add_neg]
  exact ((single_integer (hk j) hm i l).add (single_integer (hk i) hm j l).neg).rational

end SarnakK.PrimeTransfer.MarkWave.Periodic
