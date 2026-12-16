module

public import SarnakK.HeckeBridgeGraded
public import SarnakK.HeckeBridgeCorrected

/-!
# Recovering global outer factors from a transported base decomposition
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

namespace Bundle
variable {e : Coordinates K} {P : Finset (𝓞 K)} {N : ℕ}
    {d : ↥P} {r : PrimeAlphabet P d}
    {S : Bundle K G B} {T : Bundle K H B}
    {ι : H →* G} {E R : 𝓞 K → G}
    {tests : Set (↥(cube e N) → G ⧸ S.Γ → ℝ)}
    {tests' : Set (↥(cube e N) → H ⧸ T.Γ → ℝ)}
    {F : ↥(cube e N) → G ⧸ S.Γ → ℝ}


open Malcev

/-- The polynomial degree condition is coordinatewise and is imposed on
the whole lattice. -/
def HasGrades (e : Coordinates K) (W : Subgroup (𝓞 K → G)) : Prop :=
  ∃ (m : ℕ) (w : Fin m → ℕ) (x : G ≃ Space m), GradedCoordinates e w x W

def Projected (S : Bundle K G B) (A : 𝓞 K → B) : Prop :=
  ∃ f ∈ S.paths, ∀ t, S.φ (f t) = A t

variable {p b : 𝓞 K} {ε γ : 𝓞 K → G} {f : 𝓞 K → H}

/-- The conclusion of transport in the projected polynomial group,
expressed in the ambient base B. -/
structure Transported (T : Bundle K H B) (S : Bundle K G B)
    (p b : 𝓞 K) (ε γ : 𝓞 K → G) (A D : 𝓞 K → B) : Prop where
  decomposition : ∀ n, A n * T.base n * D n = S.base n
  smooth : S.Projected A
  rational : S.Projected D
  left : T.Projected (fun t => (S.φ (ε t))⁻¹ * A (site b p t))
  right : T.Projected (fun t => S.φ (γ t) * (D (site b p t))⁻¹)

theorem Transported.correct {A D : 𝓞 K → B}
    (h : Transported T S p b ε γ A D)
    (hp : p ≠ 0) (hi : Inclusion T S ι)
    (h₁ : HasGrades e S.paths)
    {U : Subgroup (𝓞 K → B)} (h₂ : HasGrades e U)
    (hu : ∀ x ∈ S.paths, S.φ ∘ x ∈ U)
    (he : ε ∈ S.paths) (hr : γ ∈ S.paths)
    (hf : f ∈ T.paths) (hl : ∀ t, S.φ (ε t * ι (f t) * γ t) = S.base (site b p t)) :
    ∃ E R α ρ, Correction T S ι p b E R ε γ α f ρ ∧
      (∀ n, S.φ (E n) = A n) ∧ (∀ n, S.φ (R n) = D n) := by
  obtain ⟨m,w,x,hx⟩ := h₁
  obtain ⟨m',w',z,hz⟩ := h₂
  obtain ⟨F,hF,hφ⟩ := h.smooth
  obtain ⟨R,hR,hR'⟩ := h.rational
  obtain ⟨α,hα,hα'⟩ := h.left
  obtain ⟨ρ,hρ,hρ'⟩ := h.right
  have hl' (t) : S.φ (ι (α t)) = (S.φ (ε t))⁻¹ * A (site b p t) :=
    (hi.projection _).trans (hα' t)
  obtain ⟨E,hE,hE'⟩ := hx.extend (left_mem hi.paths he hα) hp b
  have hEF : S.φ ∘ E = S.φ ∘ F := by
    refine hz.unique (hu _ hE) (hu _ hF) hp (b := b) ?_
    intro t
    rw [Function.comp_apply,Function.comp_apply,hE',hφ]
    exact project_left (hl' t)
  have hA (n) : S.φ (E n) = A n := (congrFun hEF n).trans (hφ n)
  refine ⟨E,R,α,ρ,⟨hi,hE,hR,hr,fun _ h' => hx.affine h',hα,hf,hρ,hl,?_,hE',?_⟩,hA,hR'⟩
  · intro n
    rw [hA,hR',h.decomposition]
  intro t
  rw [hR']
  exact hρ' t

end Bundle
end Lifting
end SarnakK.PrimeTransfer.MarkWave
