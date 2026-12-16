module

public import SarnakK.ProfileWindow
public import SarnakK.AngularHeight

/-!
# A common set of units for bounded translation orbits

A closed ball about the identity in the mixed algebra pulls back to
a compact subset of the norm-one group. Enlarging the representatives
by a fixed number of products with this compact set lets us use a single
finite sum at every point needed for the translation differences.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField SarnakK.Frequency
open scoped Pointwise Classical

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

theorem orbit_compact {A : Set ↥(normOne K)} (hA : IsCompact A) (k : ℕ) :
    ∃ S : Set ↥(normOne K), IsCompact S ∧
      ∀ x ∈ A, ∀ a : ↥(normOne K), ‖a.val.val - 1‖ ≤ 1 →
      ∀ j : ℕ, j ≤ k → a ^ j * x ∈ S := by
  let B := (fun a : ↥(normOne K) => a.val.val) ⁻¹' Metric.closedBall (1 : V) 1
  have hB : IsCompact B :=
    (normOne_closedEmbedding K).isCompact_preimage (isCompact_closedBall (1 : V) 1)
  induction k with
  | zero =>
    refine ⟨A, hA, ?_⟩
    intro x hx a _ j hj
    rw [show j = 0 by omega, pow_zero, one_mul]
    exact hx
  | succ k ih =>
    obtain ⟨S,hS,h⟩ := ih
    refine ⟨S ∪ B * S, hS.union (hB.mul hS), ?_⟩
    intro x hx a ha j hj
    cases j with
    | zero => exact Or.inl (h x hx a ha 0 (Nat.zero_le _))
    | succ i =>
      have hb : a ∈ B := by
        change a.val.val ∈ Metric.closedBall (1 : V) 1
        rwa [Metric.mem_closedBall, dist_eq_norm]
      rw [pow_succ', mul_assoc]
      exact Or.inr (Set.mul_mem_mul hb (h x hx a ha i (Nat.le_of_succ_le_succ hj)))

theorem orbit_window (W : C(V, ℂ)) (hW : HasCompactSupport W)
    {r : ℝ} (hr : 0 < r) (h : ∀ z, W z ≠ 0 → r ≤ mixedEmbedding.norm z)
    {A : Set ↥(normOne K)} (hA : IsCompact A) (k : ℕ) :
    ∃ E : Finset (𝓞 K)ˣ, ∀ x ∈ A, ∀ a : ↥(normOne K), ‖a.val.val - 1‖ ≤ 1 →
      ∀ j : ℕ, j ≤ k → ∀ t : ℝ, 0 < t → ∀ τ : ↥(normOne K) →ₜ* Circle,
      radialProfile τ W hW t (QuotientGroup.mk (a ^ j * x)) =
        ∑ e ∈ E, CompactFourier.wave τ⁻¹ (a ^ j * x * normUnits K e) *
          radialSlice W t (a ^ j * x * normUnits K e) := by
  obtain ⟨S,hS,hmem⟩ := orbit_compact hA k
  obtain ⟨E,hE⟩ := radialProfile_window W hW hr h hS
  refine ⟨E, ?_⟩
  intro x hx a ha j hj t ht τ
  simpa only [ite_eq_left ht] using hE τ t _ (hmem x hx a ha j hj)

theorem orbit_unit_bound {A : Set ↥(normOne K)} (hA : IsCompact A)
    (E : Finset (𝓞 K)ˣ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ A, ∀ e ∈ E, ‖x.val.val * arch K e.val‖ ≤ R := by
  have hc : IsCompact (normUnits K '' (E : Set (𝓞 K)ˣ)) :=
    (E.finite_toSet.image (normUnits K)).isCompact
  have hv : Continuous (fun u : ↥(normOne K) => u.val.val) :=
    Units.continuous_val.comp continuous_subtype_val
  obtain ⟨M,hM⟩ := (hA.mul hc).exists_bound_of_continuousOn hv.continuousOn
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx e he
  have he' : normUnits K e ∈ normUnits K '' (E : Set (𝓞 K)ˣ) := ⟨e,he,rfl⟩
  exact (hM _ (Set.mul_mem_mul hx he')).trans (le_max_right _ _)

end SarnakK.Hecke
