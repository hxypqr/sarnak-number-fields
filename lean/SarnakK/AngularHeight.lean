module

public import SarnakK.NormOneHausdorff

/-!
# Height of a character on the angular quotient

Measure the radius at the identity in the ambient mixed space before
passing to the quotient. The least admissible index gives control on
the corresponding ball and, at positive height, a witness of oscillation
on the preceding ball.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Topology
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

def angBall (n : ℕ) : Set (AngQuot K) :=
  (QuotientGroup.mk' (normUnits K).range) ''
    {u : ↥(normOne K) | ‖u.val.val - 1‖ < 1 / (1 + (n : ℝ))}

theorem angBall_open (n : ℕ) : IsOpen (angBall K n) := by
  have hc : Continuous (fun u : ↥(normOne K) => u.val.val) :=
    Units.continuous_val.comp continuous_subtype_val
  have hq : IsOpenMap (QuotientGroup.mk' (normUnits K).range) :=
    QuotientGroup.isOpenMap_coe (N := (normUnits K).range)
  have ho : IsOpen {u : ↥(normOne K) | ‖u.val.val - 1‖ < 1 / (1 + (n : ℝ))} :=
    isOpen_lt (hc.sub continuous_const).norm continuous_const
  exact hq _ ho

theorem one_mem_angBall (n : ℕ) : (1 : AngQuot K) ∈ angBall K n := by
  refine ⟨1,?_,map_one _⟩
  change ‖(1 : mixedEmbedding.mixedSpace K) - 1‖ < 1 / (1 + (n : ℝ))
  rw [sub_self,norm_zero]
  positivity

variable {K}

theorem exists_angHeight (χ : AngQuot K →ₜ* Circle) :
    ∃ n : ℕ, ∀ x ∈ angBall K n, ‖(χ x : ℂ) - 1‖ ≤ 1/2 := by
  let q := QuotientGroup.mk' (normUnits K).range
  let F : ↥(normOne K) → mixedEmbedding.mixedSpace K := fun u => u.val.val
  have hi : IsEmbedding F :=
    Units.isOpenEmbedding_val.isEmbedding.comp IsEmbedding.subtypeVal
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hc : Continuous (fun u => (χ (q u) : ℂ)) :=
    continuous_subtype_val.comp (χ.continuous.comp hq)
  let V := {u : ↥(normOne K) | ‖(χ (q u) : ℂ) - 1‖ < 1/2}
  have ho : IsOpen V := isOpen_lt (hc.sub continuous_const).norm continuous_const
  obtain ⟨U,hU,he⟩ := hi.isInducing.isOpen_iff.mp ho
  have h1 : (1 : mixedEmbedding.mixedSpace K) ∈ U := by
    change (1 : ↥(normOne K)) ∈ F ⁻¹' U
    rw [he]
    change ‖(χ (q 1) : ℂ) - 1‖ < 1/2
    rw [map_one,map_one,Circle.coe_one,sub_self,norm_zero]
    norm_num
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hU 1 h1
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  rw [add_comm (n : ℝ)] at hn
  refine ⟨n,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  have hm : u ∈ V := by
    rw [← he]
    change F u ∈ U
    apply hsub
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖u.val.val - 1‖ < 1 / (1 + (n : ℝ)) at hu
    exact hu.trans hn
  change ‖(χ (q u) : ℂ) - 1‖ < 1/2 at hm
  exact hm.le

def angHeight (χ : AngQuot K →ₜ* Circle) : ℕ := Nat.find (exists_angHeight χ)

theorem angHeight_le (χ : AngQuot K →ₜ* Circle) :
    ∀ x ∈ angBall K (angHeight χ), ‖(χ x : ℂ) - 1‖ ≤ 1/2 :=
  Nat.find_spec (exists_angHeight χ)

theorem angHeight_near (χ : AngQuot K →ₜ* Circle) (h : angHeight χ ≠ 0) :
    ∃ x ∈ angBall K (angHeight χ - 1), 1/2 < ‖(χ x : ℂ) - 1‖ := by
  have hlt : angHeight χ - 1 < angHeight χ := by omega
  by_contra hn
  apply Nat.find_min (exists_angHeight χ) hlt
  intro x hx
  exact le_of_not_gt fun hg => hn ⟨x,hx,hg⟩

end SarnakK.Hecke
