module

public import SarnakK.HeckeBridgeBundle

/-!
# Transport of the entire global and local trajectory dictionaries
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

structure Inclusion (T : Bundle K H B) (S : Bundle K G B) (ι : H →* G) : Prop where
  projection : ∀ x, S.φ (ι x) = T.φ x
  paths : ∀ x ∈ T.paths, ι ∘ x ∈ S.paths

structure Outer (T : Bundle K H B) (S : Bundle K G B)
    (ι : H →* G) (E R : 𝓞 K → G) : Prop where
  inc : Inclusion T S ι
  leftPath : E ∈ S.paths
  rightPath : R ∈ S.paths
  factor : ∀ n, S.φ (E n) * T.base n * S.φ (R n) = S.base n
  lattice : ∀ n, Compatible ι T.Γ S.Γ (R n)

namespace Outer

variable (o : Outer T S ι E R)

def wrap (n : 𝓞 K) : H ⧸ T.Γ → G ⧸ S.Γ := substitute (E n) (R n) (o.lattice n)

omit [NumberField K] in
theorem wrap_mk (n : 𝓞 K) (x : H) :
    o.wrap n (x : H ⧸ T.Γ) = ((E n * ι x * R n : G) : G ⧸ S.Γ) := rfl

theorem global {x : ↥(cube e N) → H ⧸ T.Γ}
    (hx : x ∈ (T.problem e N P tests').orbit) :
    (fun v => o.wrap v.val (x v)) ∈ (S.problem e N P tests).orbit := by
  obtain ⟨f,hf,hφ,he⟩ := hx
  refine ⟨E * (ι ∘ f) * R,S.paths.mul_mem
    (S.paths.mul_mem o.leftPath (o.inc.paths f hf)) o.rightPath,?_,?_⟩
  · intro n
    simp only [Pi.mul_apply,Function.comp_apply,map_mul,o.inc.projection,hφ,o.factor]
  intro v
  exact congrArg (o.wrap v.val) (he v)

theorem pulls {y : W → G ⧸ S.Γ} (hp : d.val ≠ 0)
    (hF : (fun v x => F v (o.wrap v.val x)) ∈ tests')
    {l : 𝓞 K → H} (hl : l ∈ T.paths)
    (hφ : ∀ t, T.φ (l t) = T.base (site (origin e N P d r) d.val t))
    (hy : ∀ v, o.wrap (site (origin e N P d r) d.val (address e N P d r v))
      (l (address e N P d r v) : H ⧸ T.Γ) = y v) :
    (S.problem e N P tests).PullsFrom (T.problem e N P tests') F y := by
  refine ⟨fun v => o.wrap v.val,hF,fun _ hx => o.global hx,?_,?_,?_⟩
  · exact fun v => (l (address e N P d r v) : H ⧸ T.Γ)
  · exact ⟨l,hl,hφ,fun _ => rfl⟩
  · intro v
    simpa only [site_address hp] using hy v

end Outer
end Bundle
end Lifting
end SarnakK.PrimeTransfer.MarkWave
