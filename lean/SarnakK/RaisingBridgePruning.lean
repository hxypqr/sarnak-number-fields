module

public import SarnakK.RaisingBridgeSpacing

/-!
# Removing weak centres

A separated family has bounded packing density. The total
contribution of all weak centres can therefore be charged against
the local threshold times the volume of the outer annulus.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {k H c : ℕ}
    {B L X ε θ C : ℝ} {f : 𝓞 K → ℂ}

theorem SlideGeometry.packing (g : SlideGeometry e B c) (hh : 0 < H)
    (hgeom : ∀ z ∈ annulus K L X, ∀ v ∈ cube e H, z+v ∈ annulus K (2*L) X)
    (hcard : ((annulus K (2*L) X).card:ℝ) ≤ C*X^dK)
    {Z : Finset (𝓞 K)} (hz : Z ⊆ annulus K L X) (hs : SeparatedCentres Z (c*H)) :
    (Z.card:ℝ) * (H:ℝ)^dK ≤ C * X^dK := by
  have ht := g.count hh hs (fun z h => hgeom z (hz h))
  exact (by exact_mod_cast ht : (Z.card:ℝ) * (H:ℝ)^dK ≤ (annulus K (2*L) X).card).trans hcard

theorem SlideGeometry.prune (g : SlideGeometry e B c) (hh : 0 < H)
    (hx : 0 < X) (ht : 0 ≤ θ)
    (hgeom : ∀ z ∈ annulus K L X, ∀ v ∈ cube e H, z+v ∈ annulus K (2*L) X)
    (hcard : ((annulus K (2*L) X).card:ℝ) ≤ C*X^dK) (hθ : θ*C ≤ ε/2)
    (hgood : ∀ Z ⊆ annulus K L X, SeparatedCentres Z (c*H) →
      ∀ F : ↥Z → 𝓞 K → ℂ, (∀ z, LocalCut e S k H z.val (F z)) →
      (∀ z, θ * (H:ℝ)^dK ≤ ‖∑ n ∈ annulus K (2*L) X, f n * F z n‖) →
      (∑ z : ↥Z, ‖∑ n ∈ annulus K (2*L) X, f n * F z n‖) ≤ ε/2 * X^dK) :
    SpacedBound e S k f L X H c ε := by
  intro Z hz hs F hf
  let G (z : 𝓞 K) := if h : z ∈ Z then F ⟨z,h⟩ else 0
  let b (z : 𝓞 K) := ‖∑ n ∈ annulus K (2*L) X, f n * G z n‖
  let p (z : 𝓞 K) := θ * (H:ℝ)^dK ≤ b z
  let Y := Z.filter p
  have hy : Y ⊆ Z := Finset.filter_subset _ _
  have hys : SeparatedCentres Y (c*H) := fun x h y h' => hs x (hy h) y (hy h')
  have h₁ : ∑ z ∈ Y, b z ≤ ε/2 * X^dK := by
    rw [← Finset.sum_attach]
    refine hgood Y (hy.trans hz) hys (fun z => G z.val) ?_
      (fun z => (Finset.mem_filter.mp z.property).2)
    intro z
    unfold G
    rw [dite_eq_left (hy z.property)]
    exact hf ⟨z.val,hy z.property⟩
  have h₂ : ∑ z ∈ Z.filter (fun z => ¬p z), b z ≤ ε/2 * X^dK := by
    calc
      _ ≤ ∑ _z ∈ Z.filter (fun z => ¬p z), θ * (H:ℝ)^dK :=
        Finset.sum_le_sum fun z h => (not_le.mp (Finset.mem_filter.mp h).2).le
      _ ≤ ∑ _z ∈ Z, θ * (H:ℝ)^dK :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = θ * (Z.card * (H:ℝ)^dK) := by rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm]
      _ ≤ θ * (C*X^dK) := mul_le_mul_of_nonneg_left (g.packing hh hgeom hcard hz hs) ht
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hθ (by positivity)
  calc
    _ = ∑ z ∈ Z, b z := by
      rw [← Finset.sum_attach Z]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp [b,G,z.property]
    _ ≤ _ := by
      rw [← Finset.sum_filter_add_sum_filter_not Z p b]
      exact (add_le_add h₁ h₂).trans_eq (by ring)

end SarnakK.PrimeTransfer
