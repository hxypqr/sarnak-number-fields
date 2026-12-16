module

public import SarnakK.HeckeBridgeOuter
public import SarnakK.HeckeBridgeCorrection

/-!
# The corrected local lift and its global extension on all residue sites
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

def adjustedRight (ι : H →* G) (p b a : 𝓞 K) (R γ : 𝓞 K → G) (ρ : 𝓞 K → H) :=
  extendRight a b R (residual p b R (fun t => right ι (γ t) (ρ t)))

variable {p b a : 𝓞 K} {q : ℕ} {ε γ : 𝓞 K → G} {α f ρ : 𝓞 K → H}

/-- The algebraic data obtained after lifting the two discrepancies.
The global extension of the rational factor will be constructed using
a modular inverse. -/
structure Correction (T : Bundle K H B) (S : Bundle K G B) (ι : H →* G)
    (p b : 𝓞 K) (E R ε γ : 𝓞 K → G) (α f ρ : 𝓞 K → H) : Prop where
  inc : Inclusion T S ι
  leftPath : E ∈ S.paths
  rightPath : R ∈ S.paths
  localPath : γ ∈ S.paths
  affine : ∀ z ∈ S.paths, ∀ x y : 𝓞 K, (fun n => z (x+y*n)) ∈ S.paths
  leftCorrection : α ∈ T.paths
  middlePath : f ∈ T.paths
  rightCorrection : ρ ∈ T.paths
  localProjection : ∀ t, S.φ (ε t * ι (f t) * γ t) = S.base (site b p t)
  globalProjection : ∀ n, S.φ (E n) * T.base n * S.φ (R n) = S.base n
  leftIdentity : ∀ t, E (site b p t) = left ι (ε t) (α t)
  rightIdentity : ∀ t, T.φ (ρ t) = S.φ (γ t) * (S.φ (R (site b p t)))⁻¹

namespace Correction

variable (c : Correction T S ι p b E R ε γ α f ρ)
include c

omit [NumberField K] in
theorem middle_projection (t : 𝓞 K) :
    T.φ (middle (α t) (f t) (ρ t)) = T.base (site b p t) := by
  rw [← c.inc.projection]
  refine project_middle ((c.localProjection t).trans (c.globalProjection (site b p t)).symm)
    ?_ ((c.inc.projection _).trans (c.rightIdentity t))
  rw [c.leftIdentity,left,map_mul,inv_mul_cancel_left]

omit [NumberField K] in
theorem outer_data
    (hΓ : ∀ n, Compatible ι T.Γ S.Γ (adjustedRight ι p b a R γ ρ n)) :
    Outer T S ι E (adjustedRight ι p b a R γ ρ) := by
  have hγ := right_mem c.inc.paths c.localPath c.rightCorrection
  refine ⟨c.inc,c.leftPath,extendRight_mem c.affine c.rightPath hγ,?_,hΓ⟩
  have he (t : 𝓞 K) : S.φ (right ι (γ t) (ρ t)) = S.φ (R (b+p*t)) :=
    project_right ((c.inc.projection _).trans (c.rightIdentity t))
  intro n
  unfold adjustedRight
  rw [extendRight_project S.φ he,c.globalProjection]

theorem wrap_local (ha : ResidueInverse p q a)
    (ht : PeriodicCosets S.Γ q (residual p b R (fun t => right ι (γ t) (ρ t))))
    (hΓ : ∀ n, Compatible ι T.Γ S.Γ (adjustedRight ι p b a R γ ρ n))
    (t : 𝓞 K) :
    (c.outer_data hΓ).wrap (site b p t) ((middle (α t) (f t) (ρ t) : H) : H ⧸ T.Γ) =
      ((ε t * ι (f t) * γ t : G) : G ⧸ S.Γ) := by
  rw [Outer.wrap_mk,c.leftIdentity]
  have hh := extendRight_coset ha ht t
  exact (QuotientGroup.mk_mul_left_cancel_iff
    (a := left ι (ε t) (α t) * ι (middle (α t) (f t) (ρ t)))).mpr hh |>.trans
      (congrArg QuotientGroup.mk (multiply (ε t) (γ t) (α t) (f t) (ρ t)))

end Correction

theorem Correction.pulls {y : W → G ⧸ S.Γ}
    (c : Correction T S ι d.val (origin e N P d r) E R ε γ α f ρ)
    (hp : d.val ≠ 0)
    (hy : ∀ v, y v = QuotientGroup.mk
      (ε (address e N P d r v) * ι (f (address e N P d r v)) * γ (address e N P d r v)))
    (ha : ResidueInverse d.val q a)
    (ht : PeriodicCosets S.Γ q (residual d.val (origin e N P d r) R
      (fun t => right ι (γ t) (ρ t))))
    (hΓ : ∀ n, Compatible ι T.Γ S.Γ (adjustedRight ι d.val (origin e N P d r) a R γ ρ n))
    (hF : (fun v x => F v ((c.outer_data hΓ).wrap v.val x)) ∈ tests') :
    (S.problem e N P tests).PullsFrom (T.problem e N P tests') F y := by
  exact Outer.pulls (e := e) (N := N) (P := P) (d := d) (r := r) (T := T) (S := S)
    (tests := tests) (tests' := tests') (F := F) (y := y) (c.outer_data hΓ) hp hF
    (middle_mem c.leftCorrection c.middlePath c.rightCorrection) c.middle_projection
    (fun v => (c.wrap_local ha ht hΓ _).trans (hy v).symm)

end Bundle
end Lifting
end SarnakK.PrimeTransfer.MarkWave
