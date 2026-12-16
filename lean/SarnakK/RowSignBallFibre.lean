module

public import SarnakK.RowSignBallBody
public import SarnakK.RadialSlice

/-!
# Uniform multiplicity of generators in moving balls
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

open Frequency Hecke Metric OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "V" => mixedEmbedding.mixedSpace K

theorem ballNormBound (K : Type) [Field K] [NumberField K] :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ, 0 < n → ∀ {r : ℝ}, r ≤ 1 →
      ∀ x : 𝓞 K, (n:ℝ)⁻¹ • arch K x ∈ ball (1 : mixedEmbedding.mixedSpace K) r →
      (Ideal.absNorm (Ideal.span {x}):ℝ) ≤ B * (n:ℝ)^(Module.finrank ℚ K) := by
  obtain ⟨a,_,ha⟩ := (isCompact_closedBall (1:mixedEmbedding.mixedSpace K) 1).exists_isMaxOn
    ⟨1,mem_closedBall_self zero_le_one⟩ (mixedEmbedding.continuous_norm K).continuousOn
  refine ⟨max 1 (mixedEmbedding.norm a),le_max_left _ _,?_⟩
  intro n hn r hr x hx
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [← div_le_iff₀ (by positivity),← norm_arch_scale hn']
  exact (ha (ball_subset_closedBall (ball_subset_ball hr hx))).trans (le_max_right _ _)

private theorem ratio_bound {r₀ : ℝ} (hr₀ : r₀ < 1) {x u : V}
    (hx : x ∈ ball (1:V) r₀) (hu : x * u ∈ ball (1:V) r₀) :
    ‖u‖ ≤ (1 + ‖(1:V)‖) / (1-r₀) := by
  rw [mem_ball,dist_eq_norm] at hx hu
  have hm := (norm_mul_le (x-1) u).trans (mul_le_mul_of_nonneg_right hx.le (norm_nonneg u))
  rw [sub_mul,one_mul,norm_sub_rev] at hm
  rw [le_div_iff₀ (by linarith)]
  linarith only [hm,hu,hr₀,norm_sub_norm_le u (x*u),norm_sub_norm_le (x*u) (1:V)]

/-- For a radius bounded away from one, two generators of the same
ideal in a common ball differ by a unit in a fixed finite set. -/
theorem ballFibreBound (e : Coordinates K) {r₀ : ℝ} (hr₀ : r₀ < 1) :
    ∃ H : ℕ, ∀ {n r : ℝ}, r ≤ r₀ →
    ∀ D : Finset (𝓞 K), (∀ x ∈ D, n⁻¹ • arch K x ∈ ball (1:V) r) →
    ∀ x ∈ D, (D.filter (fun y => Ideal.span {y} = Ideal.span {x})).card ≤ H := by
  obtain ⟨F,hF⟩ := arch_time_coordinates e
  obtain ⟨L,hL⟩ := exists_nat_gt (‖F‖ * ((1 + ‖(1:V)‖) / (1-r₀)))
  let A := centredBox e L
  refine ⟨A.card,?_⟩
  intro n r hr D hD x hx
  refine (Finset.card_le_card (t := A.image (fun u => x*u)) ?_).trans Finset.card_image_le
  intro y hy
  obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp he.symm
  have hy' : (n⁻¹ • arch K x) * arch K u.val ∈ ball (1:V) r₀ := by
    rw [smul_mul_assoc,← map_mul,hu]
    exact ball_subset_ball hr (hD _ hy)
  have h := ratio_bound hr₀ (ball_subset_ball hr (hD x hx)) hy'
  have hb := (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg F))
  rw [hF] at hb
  refine Finset.mem_image.mpr ⟨u.val,ball_to_centred e ?_,hu⟩
  intro i
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (rawTime e u.val) i).trans (hb.trans hL.le)

end SarnakK.PrimeClasses
