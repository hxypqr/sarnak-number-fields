module

public import SarnakK.GraphGeneration

/-!
# The central exclusion forces a graph of a rational automorphism
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.GraphLie
open Finset LieModule LieAlgebra PrimeTransfer.MarkWave.Lifting
open scoped Classical BigOperators

variable {J E : Type} [LieRing J] [LieAlgebra ℚ J] [LieRing E] [LieAlgebra ℚ E]
variable {a b : J →ₗ⁅ℚ⁆ E}

/-- The intersection with the central line in the first factor is
trivial. In the application the centre is one-dimensional. -/
def AvoidsCentralAxis (a b : J →ₗ⁅ℚ⁆ E) : Prop :=
  ∀ j, b j = 0 → (∀ x : E, ⁅x,a j⁆ = 0) → a j = 0

theorem central_kernel [LieRing.IsNilpotent E] (ha : Function.Surjective a)
    (hc : AvoidsCentralAxis a b) :
    ∀ j, b j = 0 → a j = 0 := by
  have he : LieIdeal.map a (LieHom.ker b) = ⊥ := by
    by_contra h
    obtain ⟨z,hz,hz',hz₀⟩ := central_direction _ h
    obtain ⟨w,rfl⟩ := LieIdeal.mem_map_of_surjective ha hz
    exact hz' (hc w.val (LieHom.mem_ker.mp w.property) hz₀)
  intro j hj
  have hm : a j ∈ LieIdeal.map a (LieHom.ker b) :=
    LieIdeal.mem_map (LieHom.mem_ker.mpr hj)
  rwa [he,LieSubmodule.mem_bot] at hm

theorem graph_equivalence [FiniteDimensional ℚ E] (ha : Function.Surjective a)
    (hb : Function.Surjective b) (h : ∀ j, b j = 0 → a j = 0) :
    ∃ φ : E ≃ₗ⁅ℚ⁆ E, ∀ j, φ (b j) = a j := by
  obtain ⟨s,hs⟩ := b.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hb)
  let f := a.toLinearMap.comp s
  have he (j : J) : f (b j) = a j := by
    have h₁ : b (s (b j)) = b j := LinearMap.congr_fun hs (b j)
    have h₂ := h (s (b j)-j) (by rw [map_sub,h₁,sub_self])
    rw [map_sub,sub_eq_zero] at h₂
    exact h₂
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨j,rfl⟩ := ha x
    exact ⟨b j,he j⟩
  have hl : ∀ x y, f ⁅x,y⁆ = ⁅f x,f y⁆ := by
    intro x y
    obtain ⟨i,rfl⟩ := hb x
    obtain ⟨j,rfl⟩ := hb y
    rw [← LieHom.map_lie,he,he,he,LieHom.map_lie]
  let g : E →ₗ⁅ℚ⁆ E := ⟨f,fun {x y} => hl x y⟩
  exact ⟨LieEquiv.ofBijective g ⟨LinearMap.injective_iff_surjective.mpr hf,hf⟩,he⟩

theorem graph_or_obstruction [FiniteDimensional ℚ E] [LieRing.IsNilpotent E]
    (hc : AvoidsCentralAxis a b) :
    Obstruction a ∨ Obstruction b ∨ ∃ φ : E ≃ₗ⁅ℚ⁆ E, ∀ j, φ (b j) = a j := by
  by_cases ha : Obstruction a
  · exact Or.inl ha
  by_cases hb : Obstruction b
  · exact Or.inr (Or.inl hb)
  have h := onto_of_no_obstruction ha
  exact Or.inr (Or.inr (graph_equivalence h (onto_of_no_obstruction hb) (central_kernel h hc)))

end SarnakK.GraphLie
