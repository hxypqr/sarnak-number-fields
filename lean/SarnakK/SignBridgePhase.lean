module

public import SarnakK.SignBridgeChart
public import SarnakK.SignBridgeAligned

/-!
# The initial sign score, including truncation loss

A single phase per box realizes the modulus before discarding sites.
The loss is bounded by the average weight of the discarded sites,
independently of the choice of waves at the starts.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField PrimeTransfer OrdinaryLaw
open scoped Classical NumberField BigOperators

variable {K I J : Type} [Field K] [NumberField K]
variable [Fintype I] [Fintype J]

def outsideCost {I : Type} [Fintype I] (χ : I ↪ 𝓞 K) (T V : Finset (𝓞 K)) : ℝ :=
  𝔼 i, if χ i ∈ V then 0 else markAt T (χ i)

theorem initial_loss (χ : I ↪ 𝓞 K) (T V : Finset (𝓞 K)) {Ω : Finset (𝓞 K)} (hv : V ⊆ Ω)
    (f : I → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    (𝔼 i, markAt T (χ i) * (weight .liouville (χ i) * f i)) ≤
      (pairing Ω (top T) (initial χ V f)).re + outsideCost χ T V := by
  rw [pairing_initial χ V f T hv,outsideCost,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun i _ => ?_
  by_cases h : χ i ∈ V
  · simp [h]
  rw [ite_eq_right h,ite_eq_right h,zero_add]
  refine mul_le_of_le_one_right (markAt_nonneg _ _) ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf i)).trans (abs_weight_le_one _ _)

def rotated (a : I → ℂ) (φ : I → J → ℂ) (u : I × J) := (a u.1 * φ u.1 u.2).re

omit [Fintype I] [Fintype J] in
theorem rotated_le {a : I → ℂ} {φ : I → J → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1)
    (hb : ∀ i j, ‖φ i j‖ ≤ 1) (u : I × J) : |rotated a φ u| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hb _ _)).trans (ha _)

theorem rotate_initial (χ : (I × J) ↪ 𝓞 K) (T V : Finset (𝓞 K)) {Ω : Finset (𝓞 K)}
    (hv : V ⊆ Ω) (φ : I → J → ℂ) (hφ : ∀ i j, ‖φ i j‖ ≤ 1) :
    ∃ a : I → ℂ, (∀ i, ‖a i‖ ≤ 1) ∧
      (𝔼 i, ‖𝔼 j, (markAt T (χ (i,j)) : ℂ) *
        ((weight .liouville (χ (i,j)) : ℂ) * φ i j)‖) ≤
      (pairing Ω (top T) (initial χ V (rotated a φ))).re + outsideCost χ T V := by
  obtain ⟨a,ha,he⟩ := rowVector_select (fun u => markAt T (χ u))
    (fun u => weight .liouville (χ u)) (fun _ => markAt_nonneg _ _) φ
  refine ⟨a,ha,?_⟩
  rw [← he,rowVector,weighted_real_pair _ _ _ (fun _ => markAt_nonneg _ _)]
  exact initial_loss χ T V hv _ (rotated_le ha hφ)

variable (e : Coordinates K) {H : ℕ} (hH : 0 < H) (A : Finset (𝓞 K)) (z : ModRing K H)

def address (e : Coordinates K) {H : ℕ} (hH : 0 < H)
    (A : Finset (𝓞 K)) (z : ModRing K H) :
    (↥(alignedClass H A z) × ↥(cube e H)) ↪ 𝓞 K :=
  ⟨fun i => i.1.val + i.2.val,alignedClass_embedding e H A hH z⟩

def omitted (T V : Finset (𝓞 K)) (n : 𝓞 K) :=
  𝔼 x : ↥(cube e H), if n+x.val ∈ V then 0 else markAt T (n+x.val)

theorem outside_aligned (T V : Finset (𝓞 K)) :
    outsideCost (address e hH A z) T V = 𝔼 n : ↥(alignedClass H A z), omitted e (H:=H) T V n.val :=
  average_rows _

end SarnakK.WeightedDescent.Harmonic
