module

public import SarnakK.KaiKBoxBudget
public import SarnakK.KaiKBoxDomain

/-!
# A common cube in two dilated polyhedral cutoffs
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical
open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "G" => 𝓞 K

/-- The degree and coordinate system determine the threshold independently
of the prime supply and of all cutoffs. The side and step can be specified
before seeing the starting point. -/
theorem cube_mean_of_preimage (e : Coordinates K) :
    ∀ᶠ D : ℕ in atTop, ∀ {A : BallSupply K} {k H Q d l : ℕ} {I J : Set G}
      {p q z : G} {S : Finset G} {u : G → ℂ},
      k ≤ D → CutRegion k I → CutRegion k J → (∀ n ∈ I, n-z ∈ cube e H) →
      0 < Q → Q ≤ H → p ∈ A.T Q → (∀ n, n ∈ S ↔ p*n ∈ I ∧ q*n ∈ J) →
      0 < d → d ≤ D^2 → 0 < l → (l:ℝ)*D^10 ≤ H/(Q:ℝ) →
      (∀ n ∈ S, ‖u n‖ ≤ 1) →
      ((2*D:ℝ)^5)⁻¹*((H:ℝ)^dK/(Q:ℝ)^dK) ≤ ‖∑ n ∈ S, u n‖ →
      ∃ m ∈ S, (∀ t ∈ cube e l, m + d*t ∈ S) ∧
        ((D^10:ℕ):ℝ)⁻¹ < ‖𝔼 t : ↥(cube e l), u (m + d*t.val)‖ := by
  obtain ⟨M,hM,hdiam⟩ := preimage_diameter e
  have hdK : 0 < dK := Module.finrank_pos
  filter_upwards [box_budget hdK hM, eventually_gt_atTop 0] with D hc hD
  intro A k H Q d l I J p q z S u hk hi hj hz hQ hH hp hs hd hd' hl hl' hu hsum
  have hr : 1 ≤ H/(Q:ℝ) := (one_le_div (Nat.cast_pos.mpr hQ)).mpr (Nat.cast_le.mpr hH)
  let N := ⌈M*(H/(Q:ℝ))⌉₊
  obtain ⟨hR,hbudget⟩ := hc _ k d l hr hk hd hd' hl'
  have hne : S.Nonempty := by
    by_contra! hempty
    rw [hempty, Finset.sum_empty, norm_zero] at hsum
    have := hQ.trans_le hH
    exact (not_lt.mpr hsum) (by positivity)
  have hdist (m) (hm : m ∈ S) (n) (hn : n ∈ S) : ‖rawTime e (m-n)‖ ≤ N :=
    (hdiam A H Q hQ p hp z m n (hz _ ((hs _).mp hm).1)
      (hz _ ((hs _).mp hn).1)).trans (Nat.le_ceil _)
  obtain ⟨hS,E,hE,he⟩ := preimage_boundary e hi hj hs (by positivity : 0 < d*l) hR hne hdist
  have h0 : (0:G) ∈ cube e l := by simp [mem_cube_coords,hl]
  let _ : Nonempty ↥(cube e l) := ⟨⟨0,h0⟩⟩
  rw [← div_pow] at hsum
  obtain ⟨m,hm,hmt,hmean⟩ := large_translate S E u (fun t : ↥(cube e l) => (d:G)*t.val)
    (δ := ((D^10:ℕ):ℝ)⁻¹) (by positivity) hu
    (fun n hn hn' t => he n hn hn' _ (cube_scale_mem e hd le_rfl t.property))
    ((add_le_add hE (mul_le_mul_of_nonneg_right hS (by positivity))).trans_lt
      (hbudget.trans_le hsum))
  exact ⟨m,hm,fun t ht => hmt ⟨t,ht⟩,hmean⟩

end SarnakK.PrimeTransfer.MarkGraph
