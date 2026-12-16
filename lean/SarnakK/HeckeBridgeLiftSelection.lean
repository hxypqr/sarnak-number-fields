module

public import SarnakK.HeckeBridgeAlternative
public import SarnakK.HeckeBridgeTransportBase

/-!
# Keep the chosen smooth and rational lifts when extending the left factor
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
local notation "W" => Slice (cubeClasses e P N) d r


variable {p b : 𝓞 K} {ε γ : 𝓞 K → G} {f α ρ : 𝓞 K → H}
    {A D : 𝓞 K → B}

/-- Equality in the base can be checked on one nonzero progression.
This works also for a proper projected subgroup of B. -/
def UniqueProjection (S : Bundle K G B) : Prop :=
  ∀ {p b : 𝓞 K} {f g : 𝓞 K → G}, p ≠ 0 → f ∈ S.paths → g ∈ S.paths →
    (∀ t, S.φ (f (b+p*t)) = S.φ (g (b+p*t))) → S.φ ∘ f = S.φ ∘ g

/-- Use a prescribed lift R of the global rational term and prescribed
lifts of the two discrepancies. These lifts can therefore be chosen
by a bounded linear section of the relevant coefficient spaces. -/
theorem Transported.selected (h : Transported T S p b ε γ A D)
    (hp : p ≠ 0) (hi : Inclusion T S ι) (h₁ : HasGrades e S.paths) (hu : S.UniqueProjection)
    (he : ε ∈ S.paths) (hr : γ ∈ S.paths)
    (hf : f ∈ T.paths) (hl : ∀ t, S.φ (ε t * ι (f t) * γ t) = S.base (site b p t))
    (hR : R ∈ S.paths) (hD : ∀ n, S.φ (R n) = D n)
    (ha : α ∈ T.paths) (ha' : ∀ t, T.φ (α t) = (S.φ (ε t))⁻¹ * A (site b p t))
    (hρ : ρ ∈ T.paths) (hρ' : ∀ t, T.φ (ρ t) = S.φ (γ t) * (D (site b p t))⁻¹) :
    ∃ E, Correction T S ι p b E R ε γ α f ρ ∧ ∀ n, S.φ (E n) = A n := by
  obtain ⟨_,_,_,hx⟩ := h₁
  obtain ⟨F,hF,hφ⟩ := h.smooth
  obtain ⟨E,hE,hE'⟩ := hx.extend (left_mem hi.paths he ha) hp b
  have hEF : S.φ ∘ E = S.φ ∘ F := by
    refine hu hp hE hF (b := b) ?_
    intro t
    rw [hE',hφ]
    exact project_left ((hi.projection _).trans (ha' t))
  have hA (n) : S.φ (E n) = A n := (congrFun hEF n).trans (hφ n)
  refine ⟨E,⟨hi,hE,hR,hr,fun _ h' => hx.affine h',ha,hf,hρ,hl,?_,hE',?_⟩,hA⟩
  · intro n
    rw [hA,hD,h.decomposition]
  intro t
  rw [hD]
  exact hρ' t

namespace Alternative

def rebase (a : Alternative S) (g : 𝓞 K → B) : Alternative S :=
  { a with T := a.T.rebase g, inc := ⟨a.inc.projection,a.inc.paths⟩ }

variable [PseudoMetricSpace G] (a : Alternative S) {g : 𝓞 K → B}
    {l : 𝓞 K → G} {y u z : 𝓞 K → a.H}

theorem realizes_of_lifts
    (h : Transported (a.T.rebase g) S p b ε γ A D)
    (hp : p ≠ 0) (h₁ : HasGrades e S.paths) (hu : S.UniqueProjection)
    (he : ε ∈ S.paths) (hr : γ ∈ S.paths)
    (hf : y ∈ a.T.paths) (hl : ∀ t, l t = ε t * a.ι (y t) * γ t)
    (hφ : ∀ t, S.φ (l t) = S.base (site b p t))
    (hR : R ∈ S.paths) (hD : ∀ n, S.φ (R n) = D n)
    (ha : u ∈ a.T.paths) (ha' : ∀ t, a.T.φ (u t) = (S.φ (ε t))⁻¹ * A (site b p t))
    (hρ : z ∈ a.T.paths) (hρ' : ∀ t, a.T.φ (z t) = S.φ (γ t) * (D (site b p t))⁻¹)
    (hs : ∀ E ∈ S.paths, (∀ t, E (site b p t) = left a.ι (ε t) (u t)) →
      SmoothLeft e N a.L E a.ι)
    (hq : RationalFactors a.D a.degree a.q a.X a.Y a.ι R γ z) :
    (a.rebase g).Realizes e N p b l := by
  have hi : Inclusion (a.T.rebase g) S a.ι := ⟨a.inc.projection,a.inc.paths⟩
  obtain ⟨E,c,_⟩ := h.selected hp hi h₁ hu he hr hf (fun t => by rw [← hl,hφ])
    hR hD ha ha' hρ hρ'
  exact ⟨E,R,ε,γ,u,y,z,c,hl,hs _ c.leftPath c.leftIdentity,hq⟩

end Alternative
end Bundle
end Lifting
end SarnakK.PrimeTransfer.MarkWave
