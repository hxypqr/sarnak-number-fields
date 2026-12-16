module

public import SarnakK.HeckeBridgeLiftSelection

/-!
# Lifting an entire projected transport table to one fixed subgroup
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


open Transport

namespace Alternative

variable [PseudoMetricSpace G] (a : Alternative S)

/-- The estimates on a fixed filtered inclusion, independent of the
local orbit. The smooth discrepancy is lifted with inverse sign, since
it appears on the right of the local smooth term. -/
structure Bounds (a : Alternative S) (e : Coordinates K) (P : Finset (𝓞 K)) (N : ℕ)
    (s : Sizes (𝓞 K → G)) (p q w : Sizes (𝓞 K → B)) : Prop where
  ambient : ∃ U, HasGrades e U ∧ S.image ≤ U
  graded : HasGrades e S.paths
  denominator : 0 < a.q
  laws : Laws a.D a.degree a.X
  map : MapBound a.D a.degree a.Y a.X a.ι
  zero : ∀ j, a.Y 1 j = 0
  smooth_proj : ∀ ε ∈ S.paths, s.smooth ε → p.smooth (S.φ ∘ ε)
  rat_proj : ∀ γ ∈ S.paths, s.rational γ → p.rational (S.φ ∘ γ)
  rat_bound : ∀ γ ∈ S.paths, s.rational γ → RationalPath a.X a.q γ
  smooth_image : ∀ A, q.smooth A → A ∈ S.image
  global_rat : ∀ D, q.rational D → ∃ R ∈ S.paths,
    (∀ t, S.φ (R t) = D t) ∧ RationalPath a.X a.q R
  lift_rat : ∀ y ∈ a.T.image, w.rational y → ∃ z ∈ a.T.paths,
    (∀ t, a.T.φ (z t) = y t) ∧ RationalPath a.Y a.q z
  lift_smooth : ∀ y ∈ a.T.image, w.smooth y → ∃ u ∈ a.T.paths,
    (∀ t, a.T.φ (u t) = (y t)⁻¹) ∧
    ∀ ε ∈ S.paths, s.smooth ε → ∀ (d : ↥P) (r : PrimeAlphabet P d), d.val ≠ 0 →
      ∀ E ∈ S.paths, (∀ t, E (site (origin e N P d r) d.val t) = left a.ι (ε t) (u t)) →
        SmoothLeft e N a.L E a.ι


variable {s : Sizes (𝓞 K → G)} {p q w : Sizes (𝓞 K → B)} {m : ℕ} {ρ b : ℝ}

/-- Incidence of a local path with the subgroup specified by a. -/
def Factors (s : Sizes (𝓞 K → G)) (l : 𝓞 K → G) : Prop :=
  ∃ ε ∈ S.paths, ∃ γ ∈ S.paths, ∃ f ∈ a.T.paths,
    s.smooth ε ∧ s.rational γ ∧ ∀ t, l t = ε t * a.ι (f t) * γ t

variable [∀ d, Fintype (PrimeAlphabet P d)]

theorem realize_table (c : a.Bounds e P N s p q w)
    (z : BaseList S a.T e P N p q w ρ b m)
    (hd : d.val ≠ 0) (hgood : ¬ z.exceptional d r)
    {l : 𝓞 K → G} (hl : ∀ t, S.φ (l t) = S.base (site (origin e N P d r) d.val t))
    (hf : a.Factors s l) :
    ∃ i, (a.rebase ((z.value i).modify S.base)).Realizes e N d.val (origin e N P d r) l := by
  obtain ⟨ε,he,γ,hr,f,hf,hε,hγ,h⟩ := hf
  have hφ (t) : S.φ (ε t * a.ι (f t) * γ t) = S.base (site (origin e N P d r) d.val t) :=
    by rw [← h,hl]
  have hu := projected_decomposition a.inc he hr hf
    (c.smooth_proj _ he hε) (c.rat_proj _ hr hγ) hφ
  obtain ⟨i,hi⟩ := z.cover d r hgood _ hu
  obtain ⟨R,hR,hD,hq⟩ := c.global_rat _ (z.good i).rat
  obtain ⟨u,ha,ha',hs⟩ := c.lift_smooth _ hi.left hi.small
  obtain ⟨y,hy,hy',hy''⟩ := c.lift_rat _ hi.right hi.rat
  obtain ⟨U,hU,hU'⟩ := c.ambient
  simp only [Pair.error,Pi.mul_apply,Pi.inv_apply,Function.comp_apply,mul_inv_rev,inv_inv] at ha' hy'
  have ht : Transported (a.T.rebase ((z.value i).modify S.base)) S d.val
      (origin e N P d r) ε γ (z.value i).left (z.value i).right :=
    ⟨fun n => congrFun ((z.value i).reconstruct S.base) n,c.smooth_image _ (z.good i).small,
      ⟨R,hR,hD⟩,⟨u,ha,ha'⟩,⟨y,hy,hy'⟩⟩
  exact ⟨i,a.realizes_of_lifts ht hd c.graded hU hU' he hr hf h hl hR hD ha ha' hy hy'
    (hs ε he hε d r hd) ⟨c.denominator,c.laws,c.map,c.zero,hq,c.rat_bound _ hr hγ,hy''⟩⟩

end Alternative
end Bundle
end Lifting
end SarnakK.PrimeTransfer.MarkWave
