module

public import SarnakK.HeckeBridgeExtendTerms
public import SarnakK.MarkWaveWeighted

/-!
# Affine extension and uniqueness for graded subgroup coordinates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open NumberField OrdinaryLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin dK
variable {p b : 𝓞 K} {d r : ℕ}

variable {w : Fin r → ℕ} {f g : 𝓞 K → Space r}

theorem GradedPath.unique (hf : GradedPath e w f) (hg : GradedPath e w g) (hp : p ≠ 0)
    (he : ∀ t, f (b+p*t) = g (b+p*t)) : f = g := by
  funext n i
  exact congrFun ((hf i).along.unique (hg i).along hp (b := b)
    (fun t => congrFun (he t) i)) n

theorem GradedPath.extend (hf : GradedPath e w f) (hp : p ≠ 0) (b : 𝓞 K) :
    ∃ g, GradedPath e w g ∧ ∀ t, g (b+p*t) = f t := by
  choose a ha h using fun i => (hf i).extend hp b
  exact ⟨fun n i => a i n,ha,fun t => funext fun i => h i t⟩

/-- Characterize a trajectory subgroup by the degrees of its coordinates. -/
def GradedCoordinates {G : Type} [Group G] (e : Coordinates K)
    (w : Fin r → ℕ) (x : G ≃ Space r) (W : Subgroup (𝓞 K → G)) : Prop :=
  ∀ f : 𝓞 K → G, f ∈ W ↔ GradedPath e w (x ∘ f)

namespace GradedCoordinates
variable {G : Type} [Group G] {x : G ≃ Space r} {W : Subgroup (𝓞 K → G)}
    {F H : 𝓞 K → G}

theorem affine (h : GradedCoordinates e w x W) (hf : F ∈ W) (a b : 𝓞 K) :
    (fun n => F (a+b*n)) ∈ W :=
  (h _).mpr (((h F).mp hf).affine (AddMonoidHom.mulLeft b) a)

theorem unique (h : GradedCoordinates e w x W) (hf : F ∈ W) (hg : H ∈ W)
    (hp : p ≠ 0) (he : ∀ t, F (b+p*t) = H (b+p*t)) : F = H := by
  have hi := ((h F).mp hf).unique ((h H).mp hg) hp (b := b)
    (fun t => congrArg x (he t))
  exact funext fun n => x.injective (congrFun hi n)

theorem extend (h : GradedCoordinates e w x W) (hf : F ∈ W)
    (hp : p ≠ 0) (b : 𝓞 K) : ∃ g ∈ W, ∀ t, g (b+p*t) = F t := by
  obtain ⟨y,hy,he⟩ := ((h F).mp hf).extend hp b
  refine ⟨x.symm ∘ y,(h _).mpr ?_,?_⟩
  · rwa [← Function.comp_assoc,Equiv.self_comp_symm,Function.id_comp]
  intro t
  simp only [Function.comp_apply,he,Equiv.symm_apply_apply]

end GradedCoordinates
end SarnakK.Malcev
