module

public import SarnakK.MarkWaveScaledArithmetic

/-!
# Sections and translation estimates for rescaled subgroup candidates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Lifting
open scoped Classical BigOperators

theorem le_conjugateCost (k s : ℕ) : k ≤ conjugateCost k s k := by
  have hl := lawCost_pos k s k
  have hk : k ≤ lawCost k s k := by
    unfold lawCost polyCost
    exact (Nat.le_succ k).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  exact hk.trans ((Nat.le_mul_of_pos_right _ (pow_pos hl s)).trans (Nat.le_mul_of_pos_right _ hl))

namespace Lifting.Bundle.Flag.Arithmetic

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B : Type} [Group G] [Group B] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G]
    {S : Bundle K G B} {d k s t u : ℕ} {F : Flag e S d k s}
local notation "X" => F.space.coord

theorem section_scaled (h : F.Arithmetic) (A : Triangular X)
    (ht : 0 < t) (hu : shiftCost k s t * t ≤ u) :
    Nonempty (SectionBound (scaledLattice (H := G) X t) (Fintype.card F.space.I) u) := by
  have hp : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have h₁ : ∀ x : G ⧸ scaledLattice (H := G) X t, ∃ a : G, (a : G ⧸ scaledLattice (H := G) X t) = x ∧ ‖X a‖ ≤ t := by
    intro x
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨a,z,hz,hx,ha⟩ := A.reps ht x
    exact ⟨a,by rw [hx,QuotientGroup.mk_mul_of_mem a hz],ha⟩
  choose f he hf using h₁
  let c := Fintype.equivFin F.space.I
  let z x := X (f x) ∘ c.symm
  have hz (x) : ‖z x‖ ≤ t := by
    apply (pi_norm_le_iff_of_nonneg hp.le).mpr
    intro i
    exact (norm_le_pi_norm (X (f x)) (c.symm i)).trans (hf x)
  have hd (x y) : ‖X (f x) - X (f y)‖ ≤ ‖z x-z y‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [z,Pi.sub_apply,Function.comp_apply,Equiv.symm_apply_apply] using
      norm_le_pi_norm (z x-z y) (c i)
  refine ⟨⟨f,he,fun x => (t:ℝ)⁻¹ • z x,?_,?_⟩⟩
  · intro x
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp,mul_one]
    exact hz x
  intro x y
  refine (h.dist_le ht (hf x) (hf y)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hd x y) (Nat.cast_nonneg _)).trans ?_
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [← div_eq_mul_inv,le_div_iff₀ hp]
  exact_mod_cast hu

theorem reps_scaled (h : F.Arithmetic) (A : Triangular X)
    (ht : 0 < t) (hu : shiftCost k s t * t ≤ u) :
    Representatives (scaledLattice (H := G) X t) (MarkWave.conjugateCost u s u) := by
  have hv := (Nat.le_mul_of_pos_right _ ht).trans (hu.trans (le_conjugateCost u s))
  intro x
  obtain ⟨a,z,hz,he,ha⟩ := A.reps ht x
  exact ⟨a,z,hz,he,(h.diameter _ _).trans (by exact_mod_cast MarkWave.conjugateCost_pos u s u),
    fun _ _ => (h.translate ht ha _ _).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) dist_nonneg)⟩

theorem data_scaled (h : F.Arithmetic) (A : Triangular X)
    (ht : 0 < t) (hd : k.factorial ∣ t) (hu : k*t ≤ u) (hb : dilationCost s k t ≤ u)
    (ha : shiftCost k s t * t ≤ u) {g : 𝓞 K → B} (hg : g ∈ S.image) (n : ℕ) :
    Data (Tag.family (RationalFlag e s)) (F.scaledBundle t g) n u := by
  have hk : k ≤ u := (Nat.le_mul_of_pos_right _ ht).trans hu
  let F' := F.scale h ht hu g
  refine ⟨⟨d,F',h.scaled A ht hd hu hb g,h.reps_scaled A ht ha⟩,
    ⟨_,F.card.trans hk,h.section_scaled A ht ha⟩,hg,?_⟩
  exact fun he => F'.injective (F'.rank.symm.trans he)

end Lifting.Bundle.Flag.Arithmetic
end SarnakK.PrimeTransfer.MarkWave
