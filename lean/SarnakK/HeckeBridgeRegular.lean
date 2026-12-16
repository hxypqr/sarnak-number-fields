module

public import SarnakK.HeckeBridgeSubstitute
public import SarnakK.MarkWaveAllowed

/-!
# Regular observables on quotient spaces and compact coordinate nets
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

variable [PseudoMetricSpace G] [PseudoMetricSpace H]
    {Γ : Subgroup G} {Λ : Subgroup H} {e : Coordinates K} {N u v L q : ℕ}
    {F : ↥(cube e N) → G ⧸ Γ → ℝ}

/-- Uniform Lipschitz bound over all choices of representatives. -/
def Regular (e : Coordinates K) (N u : ℕ) (Γ : Subgroup G)
    (F : ↥(cube e N) → G ⧸ Γ → ℝ) : Prop :=
  (∀ a x, |F a x| ≤ 1) ∧ ∃ q : ℕ, 0 < q ∧ q ≤ u ∧ ∃ k ≤ u, ∃ B : Fin k → LinearCut K,
    ∀ a b : ↥(cube e N), reduceMod K q a.val = reduceMod K q b.val →
    (∀ i, cutAt (B i) a.val ↔ cutAt (B i) b.val) → ∀ x y : G,
      |F a (x : G ⧸ Γ) - F b (y : G ⧸ Γ)| ≤ u * (‖pt e N a.val - pt e N b.val‖ + dist x y)

theorem Regular.mono (h : Regular e N u Γ F) (hu : u ≤ v) : Regular e N v Γ F := by
  obtain ⟨h,q,hq,hq',k,hk,B,hB⟩ := h
  exact ⟨h,q,hq,hq'.trans hu,k,hk.trans hu,B,fun a b ha hb x y =>
    (hB a b ha hb x y).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (by positivity))⟩

/-- A bounded section of the quotient. No continuity is required of
the section. Its coordinates dominate distances between its values. -/
structure SectionBound (Γ : Subgroup G) (r L : ℕ) where
  rep : G ⧸ Γ → G
  lift : ∀ x, (rep x : G ⧸ Γ) = x
  label : G ⧸ Γ → Fin r → ℝ
  norm : ∀ x, ‖label x‖ ≤ 1
  dist_le : ∀ x y, dist (rep x) (rep y) ≤ L * ‖label x - label y‖

variable {r : ℕ}

theorem Regular.allowed (h : Regular e N u Γ F) (s : SectionBound Γ r L)
    (hv : u*(L+1) ≤ v) : Allowed e N s.label v F := by
  obtain ⟨h,q,hq,hq',k,hk,B,hB⟩ := h
  have hu : u ≤ v := (Nat.le_mul_of_pos_right _ (Nat.succ_pos L)).trans hv
  let i := Fin.castLE (hk.trans hu)
  let C := Function.extend i B (fun _ => (0,0))
  have hi : Function.Injective i := fun _ _ h' => Fin.ext (congrArg (@Fin.val v) h')
  have he (j) : C (i j) = B j := hi.extend_apply _ _ _
  refine ⟨h,q,hq,hq'.trans hu,C,?_⟩
  intro a b ha hb x y
  have h₁ := hB a b ha (fun j => by simpa only [he] using hb (i j)) (s.rep x) (s.rep y)
  rw [s.lift,s.lift] at h₁
  have h₂ : (u:ℝ)*L ≤ v := by
    exact_mod_cast (Nat.mul_le_mul_left u (Nat.le_succ L)).trans hv
  refine h₁.trans ?_
  rw [mul_add,mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (norm_nonneg _)) ?_
  refine (mul_le_mul_of_nonneg_left (s.dist_le _ _) (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)

end Lifting
end SarnakK.PrimeTransfer.MarkWave
