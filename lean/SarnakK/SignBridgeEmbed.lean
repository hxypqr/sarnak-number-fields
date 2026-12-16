module

public import SarnakK.SignBridgePhase
public import SarnakK.SignBridgeEnergy

/-!
# Zero extension from disjoint aligned boxes

Each coordinate is sent to its actual site in the carrier. This is
a linear isometry because the aligned boxes are disjoint. The
square-root multiplier commutes with it for the actual top mark.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField PrimeTransfer OrdinaryLaw Hecke
open scoped Classical NumberField

variable {I J : Type} [Fintype I] [Fintype J] (χ : I ↪ J)

def write (x : EuclideanSpace ℝ I) : EuclideanSpace ℝ J :=
  WithLp.toLp 2 fun j => if h : ∃ i, χ i = j then x h.choose else 0

omit [Fintype J] in
theorem write_inside (x : EuclideanSpace ℝ I) (i : I) : write χ x (χ i) = x i := by
  have h : ∃ j, χ j = χ i := ⟨i,rfl⟩
  unfold write
  simp only [dite_eq_left h,χ.injective h.choose_spec]

omit [Fintype J] in
theorem write_outside (x : EuclideanSpace ℝ I) (j : J) (h : ¬∃ i, χ i = j) :
    write χ x j = 0 := by
  unfold write
  simp only [dite_eq_right h]

theorem write_norm (x : EuclideanSpace ℝ I) : ‖write χ x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image χ))
      (f:=fun j => write χ x j ^ 2) ?_,Finset.sum_image χ.injective.injOn]
  · exact Finset.sum_congr rfl fun i _ => by rw [write_inside]
  intro j _ hj
  rw [write_outside χ x j (by simpa using hj),zero_pow (by decide)]

def inclusion : EuclideanSpace ℝ I →ₗᵢ[ℝ] EuclideanSpace ℝ J where
  toFun := write χ
  map_add' x y := by
    ext j
    by_cases h : ∃ i, χ i = j
    · obtain ⟨i,rfl⟩ := h
      simp [write_inside]
    · simp [write_outside χ _ j h]
  map_smul' r x := by
    ext j
    by_cases h : ∃ i, χ i = j
    · obtain ⟨i,rfl⟩ := h
      simp [write_inside]
    · simp [write_outside χ _ j h]
  norm_map' := write_norm χ

theorem weight_inclusion (w : J → ℝ) (x : EuclideanSpace ℝ I) :
    weightMap w (inclusion χ x) = inclusion χ (weightMap (fun i => w (χ i)) x) := by
  ext j
  change Real.sqrt (w j) * write χ x j = write χ _ j
  by_cases h : ∃ i, χ i = j
  · obtain ⟨i,rfl⟩ := h
    rw [write_inside,write_inside]
    rfl
  · rw [write_outside χ _ _ h,write_outside χ _ _ h,mul_zero]

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K} {H : ℕ}
    {A Ω : Finset (𝓞 K)} {z : ModRing K H}

structure Addresses (e : Coordinates K) (H : ℕ) (A : Finset (𝓞 K)) (z : ModRing K H)
    (Ω : Finset (𝓞 K)) : Prop where
  pos : 0 < H
  inside : ∀ n ∈ alignedClass H A z, ∀ x ∈ cube e H, n+x ∈ Ω

namespace Addresses

variable (h : Addresses e H A z Ω)

def place : (↥(alignedClass H A z) × ↥(cube e H)) ↪ ↥Ω :=
  ⟨fun i => ⟨i.1.val+i.2.val,h.inside _ i.1.property _ i.2.property⟩,
    fun _ _ he => alignedClass_embedding e H A h.pos z (congrArg Subtype.val he)⟩

def lift : EuclideanSpace ℝ (↥(alignedClass H A z) × ↥(cube e H)) →ₗᵢ[ℝ] Space Ω :=
  inclusion h.place

theorem act (T : Finset (𝓞 K)) (x : EuclideanSpace ℝ (↥(alignedClass H A z) × ↥(cube e H))) :
    multiplier Ω T (h.lift x) = h.lift (weightMap (alignedWeight e H A T z) x) :=
  weight_inclusion h.place (fun n => markAt T n.val) x

end Addresses
end SarnakK.WeightedDescent.Harmonic
