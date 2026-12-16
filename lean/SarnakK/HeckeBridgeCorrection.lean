module

public import SarnakK.HeckeBridgeSubstitute

/-!
# Correcting the two outer factors over a projected subgroup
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

variable {ι : H →* G} {φ : G →* B}

/-- The subgroup map is composed with the original projection. This
lets the new base be described in B without choosing coordinates on its
image subgroup. -/
def left (ι : H →* G) (ε : G) (a : H) := ε * ι a
def middle (a y r : H) := a⁻¹ * y * r
def right (ι : H →* G) (γ : G) (r : H) := (ι r)⁻¹ * γ

theorem multiply (ε γ : G) (a y r : H) :
    left ι ε a * ι (middle a y r) * right ι γ r = ε * ι y * γ := by
  simp only [left,middle,right,map_mul,map_inv]
  group

variable {ε γ : G} {a y r : H} {A g R : B}

theorem project_left (ha : φ (ι a) = (φ ε)⁻¹ * A) : φ (left ι ε a) = A := by
  rw [left,map_mul,ha,mul_inv_cancel_left]

theorem project_right (hr : φ (ι r) = φ γ * R⁻¹) : φ (right ι γ r) = R := by
  rw [right,map_mul,map_inv,hr]
  group

theorem project_middle (hy : φ (ε * ι y * γ) = A*g*R)
    (ha : φ (ι a) = (φ ε)⁻¹ * A) (hr : φ (ι r) = φ γ * R⁻¹) :
    φ (ι (middle a y r)) = g := by
  rw [← multiply (ι := ι) ε γ a y r,map_mul,map_mul,project_left ha,project_right hr] at hy
  exact mul_left_cancel (mul_right_cancel hy)

omit [NumberField K] in
theorem middle_mem {W : Subgroup (𝓞 K → H)} {A Y R : 𝓞 K → H}
    (ha : A ∈ W) (hy : Y ∈ W) (hr : R ∈ W) : (fun t => middle (A t) (Y t) (R t)) ∈ W :=
  W.mul_mem (W.mul_mem (W.inv_mem ha) hy) hr

omit [NumberField K] in
theorem left_mem {U : Subgroup (𝓞 K → G)} {W : Subgroup (𝓞 K → H)}
    (hi : ∀ f ∈ W, ι ∘ f ∈ U) {E : 𝓞 K → G} {A : 𝓞 K → H}
    (he : E ∈ U) (ha : A ∈ W) : (fun t => left ι (E t) (A t)) ∈ U :=
  U.mul_mem he (hi A ha)

omit [NumberField K] in
theorem right_mem {U : Subgroup (𝓞 K → G)} {W : Subgroup (𝓞 K → H)}
    (hi : ∀ f ∈ W, ι ∘ f ∈ U) {Y : 𝓞 K → G} {R : 𝓞 K → H}
    (hy : Y ∈ U) (hr : R ∈ W) : (fun t => right ι (Y t) (R t)) ∈ U :=
  U.mul_mem (U.inv_mem (hi R hr)) hy

end Lifting
end SarnakK.PrimeTransfer.MarkWave
