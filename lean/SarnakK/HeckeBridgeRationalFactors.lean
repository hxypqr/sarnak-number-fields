module

public import SarnakK.HeckeBridgeScalarPeriod
public import SarnakK.HeckeBridgeCorrected

/-!
# Uniform lattice and period for the corrected rational extension
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
open MvPolynomial

variable {m q d D r : ℕ} {I J : Type}
variable {G H : Type} [Group G] [Group H] {X : G → I → ℝ} {Y : H → J → ℝ}
variable {K : Type} [Field K] [NumberField K]

variable {ι : H →* G} {R γ : 𝓞 K → G} {ρ : 𝓞 K → H} {p b a : 𝓞 K}

def errorCost (D d q : ℕ) :=
  productCost D d (cost D d q) (productCost D d (cost D d (cost D d q)) q)

def extensionCost (D d q : ℕ) := productCost D d q (errorCost D d q)

theorem errorCost_pos (hD : 0 < D) (hq : 0 < q) : 0 < errorCost D d q :=
  productCost_pos hD (cost_pos hD hq)
    (productCost_pos hD (cost_pos hD (cost_pos hD hq)) hq)

theorem extensionCost_pos (hD : 0 < D) (hq : 0 < q) : 0 < extensionCost D d q :=
  productCost_pos hD hq (errorCost_pos hD hq)

structure RationalFactors (D d q : ℕ) (X : G → I → ℝ) (Y : H → J → ℝ)
    (ι : H →* G) (R γ : 𝓞 K → G) (ρ : 𝓞 K → H) : Prop where
  pos : 0 < q
  laws : Laws D d X
  inclusion : MapBound D d Y X ι
  zero : ∀ j, Y 1 j = 0
  global : RationalPath X q R
  localPath : RationalPath X q γ
  correction : RationalPath Y q ρ

namespace RationalFactors
open SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle
variable (h : RationalFactors D d q X Y ι R γ ρ)
include h

theorem error :
    RationalPath X (errorCost D d q) (residual p b R (fun t => right ι (γ t) (ρ t))) :=
  RationalPath.product (RationalPath.inverse (RationalPath.affine h.global b p) h.laws)
    (RationalPath.product (RationalPath.inverse (RationalPath.map h.correction h.inclusion) h.laws)
      h.localPath h.laws) h.laws

theorem extension :
    RationalPath X (extensionCost D d q) (adjustedRight ι p b a R γ ρ) := by
  have he : RationalPath X (errorCost D d q)
      (fun n => residual p b R (fun t => right ι (γ t) (ρ t)) (a*(n-b))) := by
    intro m x y hxy
    apply h.error (p := p) (b := b) (m := m)
    rw [map_mul,map_mul,map_sub,map_sub,hxy]
  intro m x y hxy
  exact h.laws.product (h.global hxy) (he hxy)

variable {M : ℕ} {Γ : Subgroup G}

theorem error_period (hΓ : Contains X Γ M) :
    PeriodicCosets Γ (period M D d (errorCost D d q))
      (residual p b R (fun t => right ι (γ t) (ρ t))) :=
  RationalPath.periodic h.error h.laws hΓ (errorCost_pos h.laws.pos h.pos)

theorem extension_period (hΓ : Contains X Γ M) :
    PeriodicCosets Γ (period M D d (extensionCost D d q))
      (adjustedRight ι p b a R γ ρ) :=
  RationalPath.periodic h.extension h.laws hΓ (extensionCost_pos h.laws.pos h.pos)

theorem compatible (hΓ : Contains X Γ M) (n : 𝓞 K) :
    Compatible ι (scaledLattice Y (M * conjugateCost D d D d (extensionCost D d q))) Γ
      (adjustedRight ι p b a R γ ρ n) :=
  compatible_scaled h.laws hΓ h.inclusion h.zero h.laws.pos
    (extensionCost_pos h.laws.pos h.pos)
    (show Related X _ (extensionCost D d q) (adjustedRight ι p b a R γ ρ n) _ from h.extension rfl)

end RationalFactors
end Lifting
end SarnakK.PrimeTransfer.MarkWave
