module

public import SarnakK.MixedKKaiSaving
public import SarnakK.RowSignBallLog

/-!
# A bilinear test for a full-box uniformity bound

A sum over arbitrary shifts inside the box is controlled by the
second Gowers norm. Neither set needs a Fourier expansion.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators
open OrdinaryLaw Frequency Metric

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "M" => mixedEmbedding.mixedSpace K


section
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype H]

theorem bilinear_test (f g h : H → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) (hh : ∀ x, ‖h x‖ ≤ 1) :
    ‖𝔼 x : H × H, f (x.1+x.2) * (g x.1 * h x.2)‖^4 ≤ gowersPower 1 f := by
  let L := AddMonoidHom.fst H H + AddMonoidHom.snd H H
  let φ : Bool → H × H →+ H := fun i => if i then AddMonoidHom.snd H H else AddMonoidHom.fst H H
  let w : Bool → H → ℂ := fun i => if i then h else g
  have hw : ∀ i ∈ (Finset.univ : Finset Bool), ∀ x, ‖w i x‖ ≤ 1 := by
    intro i _
    cases i
    · exact hg
    exact hh
  have ht : ∀ i ∈ (Finset.univ : Finset Bool),
      ∃ t : H →+ H × H, (∀ y, L (t y) = y) ∧ (∀ y, φ i (t y) = 0) := by
    intro i _
    cases i
    · exact ⟨(0 : H →+ H).prod (AddMonoidHom.id H),fun _ => zero_add _,fun _ => rfl⟩
    exact ⟨(AddMonoidHom.id H).prod 0,fun _ => add_zero _,fun _ => rfl⟩
  have hs := generalized_von_neumann Finset.univ Finset.univ_nonempty L φ ht f w hw
  have hp (x : H × H) : (∏ i : Bool, w i (φ i x)) = g x.1 * h x.2 := by
    rw [Fintype.prod_bool,mul_comm]
    rfl
  simp only [hp,Finset.card_univ,Fintype.card_bool] at hs
  exact hs

theorem bilinear_sets (f : H → ℂ) (D A : Finset H) :
    ‖(∑ x ∈ D, ∑ y ∈ A, f (x+y)) / ((Fintype.card H : ℂ) ^ 2)‖^4 ≤
      gowersPower 1 f := by
  let g : H → ℂ := fun x => if x ∈ D then 1 else 0
  let h : H → ℂ := fun x => if x ∈ A then 1 else 0
  have hs := bilinear_test f g h (by intro x; unfold g; split <;> simp)
    (by intro x; unfold h; split <;> simp)
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_prod,Nat.cast_mul,← sq,
    Fintype.sum_prod_type] at hs
  simpa [g,h,ite_mul,mul_ite,← Finset.sum_filter] using hs

theorem bilinear_box {B D A : Finset G} {ρ : G →+ H} (hρ : PreservesDiff B ρ)
    (hD : D ⊆ B) (hA : A ⊆ B) (h : ∀ x ∈ D, ∀ y ∈ A, x+y ∈ B) (f : G → ℝ) :
    |∑ x ∈ D, ∑ y ∈ A, f (x+y)| ≤ boxUniformity B 2 f * (Fintype.card H:ℝ)^2 := by
  let F := extendZero B ρ (fun x => (f x : ℂ))
  have h₁ := bilinear_sets F (D.image ρ) (A.image ρ)
  have h₂ : (∑ x ∈ D.image ρ, ∑ y ∈ A.image ρ, F (x+y)) =
      ((∑ x ∈ D, ∑ y ∈ A, f (x+y) : ℝ) : ℂ) := by
    rw [Finset.sum_image (hρ.injOn.mono hD),Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_image (hρ.injOn.mono hA),Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← map_add]
    exact extendZero_apply hρ _ (h x hx y hy)
  rw [h₂,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at h₁
  rw [← div_le_iff₀ (by positivity)]
  exact le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0)
    (boxUniformity_nonneg _ (by norm_num) _)
    (h₁.trans (gowersPower_extendZero_le_boxUniformity hρ 1 f))

end

end SarnakK.PrimeClasses.Kai
