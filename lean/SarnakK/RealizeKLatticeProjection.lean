module

public import SarnakK.RealizeKSymmetry

/-!
# Sup norm reduction of a discrete additive subgroup

A shortest nonzero vector is used to eliminate a coordinate of maximal
absolute value. Rounding in this direction gives control of both the
projection and a lift, with constants independent of the dimension.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
open scoped Classical BigOperators

abbrev V (r : ℕ) := Fin r → ℝ

variable {r : ℕ} {Λ : AddSubgroup (V r)} {b x : V r} {j : Fin r}

def LocFinite (Λ : AddSubgroup (V r)) : Prop :=
  ∀ R : ℝ, {x | x ∈ Λ ∧ ‖x‖ ≤ R}.Finite

structure Shortest (Λ : AddSubgroup (V r)) (b : V r) : Prop where
  mem : b ∈ Λ
  nonzero : b ≠ 0
  least : ∀ x ∈ Λ, x ≠ 0 → ‖b‖ ≤ ‖x‖

theorem LocFinite.shortest (hl : LocFinite Λ) (hne : ∃ x ∈ Λ, x ≠ 0) :
    ∃ b, Shortest Λ b := by
  obtain ⟨a,ha,han⟩ := hne
  let A := (hl ‖a‖).toFinset.erase 0
  have haa : a ∈ A := Finset.mem_erase.mpr ⟨han,(hl _).mem_toFinset.mpr ⟨ha,le_rfl⟩⟩
  obtain ⟨b,hb,hm⟩ := Finset.exists_min_image A norm ⟨a,haa⟩
  obtain ⟨hb',hb⟩ := Finset.mem_erase.mp hb
  obtain ⟨hb,hba⟩ := (hl _).mem_toFinset.mp hb
  refine ⟨b,hb,hb',fun x hx hx' => ?_⟩
  rcases le_total ‖a‖ ‖x‖ with h|h
  · exact hba.trans h
  exact hm _ (Finset.mem_erase.mpr ⟨hx',(hl _).mem_toFinset.mpr ⟨hx,h⟩⟩)

theorem Shortest.coordinate (hb : Shortest Λ b) : ∃ j, |b j| = ‖b‖ ∧ b j ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hb.nonzero
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => |b j|)
    ⟨i,Finset.mem_univ _⟩
  have he : |b j| = ‖b‖ := by
    refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun k => ?_)
    · simpa using norm_le_pi_norm b j
    simpa using hj k (Finset.mem_univ _)
  exact ⟨j,he,abs_pos.mp (he.symm ▸ norm_pos_iff.mpr hb.nonzero)⟩

def ratio (b : V r) (j : Fin r) : V r →ₗ[ℝ] ℝ :=
  (b j)⁻¹ • LinearMap.proj j

def project (b : V r) (j : Fin r) : V r →ₗ[ℝ] V r :=
  LinearMap.id - (ratio b j).smulRight b

theorem project_apply (b : V r) (j : Fin r) (x : V r) :
    project b j x = x - ratio b j x • b := rfl

theorem ratio_apply (b : V r) (j : Fin r) (x : V r) :
    ratio b j x = (b j)⁻¹ * x j := rfl

theorem ratio_self (hj : b j ≠ 0) : ratio b j b = 1 := by
  rw [ratio_apply,inv_mul_cancel₀ hj]

theorem project_self (hj : b j ≠ 0) : project b j b = 0 := by
  rw [project_apply,ratio_self hj,one_smul,sub_self]

theorem project_zero (hj : b j ≠ 0) (x : V r) : project b j x j = 0 := by
  rw [project_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ratio_apply]
  field_simp
  ring

theorem project_bound (he : |b j| = ‖b‖) (hj : b j ≠ 0) (x : V r) :
    ‖project b j x‖ ≤ 2 * ‖x‖ := by
  rw [project_apply,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,Real.norm_eq_abs,ratio_apply,abs_mul,abs_inv,← he,mul_right_comm,
    inv_mul_cancel₀ (abs_ne_zero.mpr hj),one_mul]
  simpa using norm_le_pi_norm x j

theorem int_norm (m : ℤ) (x : V r) : ‖m • x‖ = |(m:ℝ)| * ‖x‖ := by
  rw [← Int.cast_smul_eq_zsmul ℝ,norm_smul,Real.norm_eq_abs]

end SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
