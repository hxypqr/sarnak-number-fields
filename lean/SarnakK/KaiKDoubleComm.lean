module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Tactic.Group

/-! # Commutator comparison in two consecutive lower central quotients -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan.Nil.Double
open Subgroup
open scoped Classical commutatorElement

variable {G : Type} [Group G] {H J : Subgroup G} {M : Subgroup (G × G)}
    {x y a b : G} {j : ℕ}

theorem normal_layer (ha : a ∈ H) (hx : x ∈ H.lowerCentralSeries j) :
    a*x*a⁻¹ ∈ H.lowerCentralSeries j :=
  ((H.self_le_normalizer_lowerCentralSeries j ha) x).mp hx

theorem bracket_deeper (hx : x ∈ H.lowerCentralSeries j) (ha : a ∈ H) :
    ⁅x,a⁆ ∈ H.lowerCentralSeries (j+1) := commutator_mem_commutator hx ha

theorem reverse_deeper (hx : x ∈ H.lowerCentralSeries j) (ha : a ∈ H) :
    ⁅a,x⁆ ∈ H.lowerCentralSeries (j+1) := by
  rw [← commutatorElement_inv]
  exact (H.lowerCentralSeries _).inv_mem (bracket_deeper hx ha)

theorem double_deeper (hx : x ∈ H.lowerCentralSeries j) (ha : a ∈ H) (hb : b ∈ H) :
    ⁅⁅a,b⁆,x⁆ ∈ H.lowerCentralSeries (j+2) := by
  let y := b⁻¹*x*b
  have hy : y ∈ H.lowerCentralSeries j := by
    simpa [y] using normal_layer (H.inv_mem hb) hx
  have hy' := H.lowerCentralSeries_le_self j hy
  have h₁ := bracket_deeper (reverse_deeper hy hb)
    (H.mul_mem (H.mul_mem hy' ha) (H.inv_mem hy'))
  have h₂ := bracket_deeper (bracket_deeper hy ha)
    (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha))
  have he := commutatorElement_commutatorElement_conj_mul a b y
  rw [show b*y*b⁻¹ = x by unfold y; group,mul_assoc] at he
  rw [eq_inv_of_mul_eq_one_left he]
  exact (H.lowerCentralSeries (j+2)).inv_mem
    ((H.lowerCentralSeries (j+2)).mul_mem h₁ h₂)

private def commutingLayer (H : Subgroup G) (j : ℕ) (x : G) : Subgroup G where
  carrier := {a | a ∈ H ∧ ⁅a,x⁆ ∈ H.lowerCentralSeries j}
  one_mem' := ⟨H.one_mem,by rw [commutatorElement_one_left]; exact one_mem _⟩
  mul_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    refine ⟨H.mul_mem ha hb,?_⟩
    rw [commutatorElement_mul_left_eq_conj_mul]
    exact (H.lowerCentralSeries j).mul_mem (normal_layer ha hb') ha'
  inv_mem' := by
    rintro a ⟨ha,ha'⟩
    refine ⟨H.inv_mem ha,?_⟩
    rw [commutatorElement_inv_left,← commutatorElement_inv]
    simpa only [inv_inv] using normal_layer (H.inv_mem ha) ((H.lowerCentralSeries j).inv_mem ha')

theorem derived_deeper (hx : x ∈ H.lowerCentralSeries j) (ha : a ∈ H.lowerCentralSeries 1) :
    ⁅a,x⁆ ∈ H.lowerCentralSeries (j+2) := by
  have h : H.lowerCentralSeries 1 ≤ commutingLayer H (j+2) x := by
    rw [lowerCentralSeries_succ,lowerCentralSeries_zero]
    exact commutator_le.mpr fun a ha b hb =>
      ⟨commutator_le_self H (commutator_mem_commutator ha hb),double_deeper hx ha hb⟩
  exact (show a ∈ H ∧ _ from h ha).2

theorem compare_bracket (hx : x ∈ H.lowerCentralSeries j) (ha : a ∈ H) (hb : b ∈ H)
    (hy : y*x⁻¹ ∈ H.lowerCentralSeries (j+1)) (hba : b*a⁻¹ ∈ H.lowerCentralSeries 1) :
    ⁅y,b⁆ * ⁅x,a⁆⁻¹ ∈ H.lowerCentralSeries (j+2) := by
  have hx' := H.lowerCentralSeries_le_self j hx
  have hl : ⁅y,b⁆ * ⁅x,b⁆⁻¹ ∈ H.lowerCentralSeries (j+2) := by
    rw [show ⁅y,b⁆ * ⁅x,b⁆⁻¹ = ⁅y*x⁻¹,x*b*x⁻¹⁆ by simp only [commutatorElement_def]; group]
    exact bracket_deeper hy (H.mul_mem (H.mul_mem hx' hb) (H.inv_mem hx'))
  have hr : ⁅x,b⁆ * ⁅x,a⁆⁻¹ ∈ H.lowerCentralSeries (j+2) := by
    rw [show ⁅x,b⁆ * ⁅x,a⁆⁻¹ = x * ⁅b*a⁻¹,a*x⁻¹*a⁻¹⁆ * x⁻¹ by
      simp only [commutatorElement_def]; group]
    exact normal_layer hx' (derived_deeper (normal_layer ha ((H.lowerCentralSeries j).inv_mem hx)) hba)
  simpa only [mul_assoc,inv_mul_cancel_left] using (H.lowerCentralSeries (j+2)).mul_mem hl hr

end SarnakK.PrimeClasses.Kai.Vaughan.Nil.Double
