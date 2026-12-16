module

public import SarnakK.HeckeBridgeProjectedPull
public import SarnakK.HeckeBridgeJetSplit
public import SarnakK.HeckeBridgeTransportRelax

/-!
# Quantitative additive layers of a filtered projection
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

namespace Bundle.Flag
open Interpolation Malcev Hecke OrdinaryLaw
variable {e : Coordinates K} {d k s u v n h i L D Q M : ℕ} {P : Finset (𝓞 K)}
    [PseudoMetricSpace G] {S : Bundle K G B} {F : Flag e S d k s}
    {g γ E R : 𝓞 K → G}
local notation "dK" => Module.finrank ℚ K
local notation "X" => F.space.coord

open Transport
variable {r q W C Z N V : ℕ} {x y : 𝓞 K → B}

/-- One quotient of a filtration of projected paths. The price of
changing coordinates is uniform, independent of the input path,
and applies at both scales. -/
structure Plane (F : Flag e S d k s) (P : Finset (𝓞 K)) (i h C : ℕ)
    (price : ℕ → ℕ) (U V : Subgroup (𝓞 K → B)) where
  A : Type
  [additive : AddCommGroup A]
  layer : Layer U V A
  jet : Jet e s A
  card : Fintype.card (jet.I 0) ≤ C
  M : ∀ d : ↥P, PrimeAlphabet P d → A →+ A
  R : ℕ
  pos : 0 < R
  bound : R ≤ C
  action : jet.Action P (2^i*h) h R M
  preserves : ∀ d r, ∀ x ∈ U, restrict e (2^i*h) P d r x ∈ U
  commute : ∀ d r, ∀ x ∈ U, layer.proj (restrict e (2^i*h) P d r x) = M d r (layer.proj x)
  smooth : ∀ W, ∀ x ∈ U, (F.pack h W).smooth x →
    jet.Small h (price W) (layer.proj x)
  rational : ∀ W, ∀ x ∈ U, (F.pack h W).rational x →
    jet.Rational (price W).factorial (layer.proj x)
  small : ∀ W x, jet.Small (2^i*h) W x → (F.pack (2^i*h) (price W)).smooth (layer.lift x)
  rat : ∀ W x, jet.Rational W.factorial x → (F.pack (2^i*h) (price W)).rational (layer.lift x)

attribute [instance] Plane.additive

/-- The target group is contained in every term of the chain. -/
structure Plan (F : Flag e S d k s) (P : Finset (𝓞 K)) (i h C : ℕ) (price : ℕ → ℕ)
    (U : ℕ → Subgroup (𝓞 K → B)) (H : Subgroup (𝓞 K → B)) (m : ℕ) : Prop where
  start : U 0 = S.image
  inside : ∀ j, j < m → H ≤ U (j+1)
  layer : ∀ j, j < m → Nonempty (Plane F P i h C price (U j) (U (j+1)))

theorem Plan.take {U : ℕ → Subgroup (𝓞 K → B)} {H : Subgroup (𝓞 K → B)}
    {price : ℕ → ℕ} {j m : ℕ} (a : Plan F P i h C price U H m) (hj : j ≤ m) :
    Plan F P i h C price U H j :=
  ⟨a.start,fun l hl => a.inside l (hl.trans_le hj),fun l hl => a.layer l (hl.trans_le hj)⟩

def correctedSize (z k s C W V : ℕ) :=
  let L := inverseSize k s (pullSize z s C V)
  productSize k s L W + productSize k s W L + productSize k s W V + productSize k s V W

theorem correctedSize_tower {k s C W V : ℕ → ℕ} (z : ℕ)
    (hk : TowerBound k) (hs : TowerBound s) (hC : TowerBound C)
    (hw : TowerBound W) (hv : TowerBound V) :
    TowerBound (fun n => correctedSize z (k n) (s n) (C n) (W n) (V n)) := by
  have hl := inverseSize_tower hk hs (pullSize_tower z hs hC hv)
  exact (((productSize_tower hk hs hl hw).add (productSize_tower hk hs hw hl)).add
    (productSize_tower hk hs hw hv)).add (productSize_tower hk hs hv hw)

namespace Plane
variable {U H : Subgroup (𝓞 K → B)} {price : ℕ → ℕ} {L' Y : ℕ}
    (a : Plane F P i h C price U H)

theorem bounds (ha : F.Arithmetic) (hc : Expansion e P i L') (hh : s+1 ≤ h)
    (hz : correctedSize dK k s L' W (price Y) ≤ Z) :
    SectionBounds a.layer (restrict e (2^i*h) P) a.M
      (F.pack h W) (F.pack (2^i*h) (price Y)) (F.pack h Z)
      (a.jet.sizes h (price W) (price W).factorial)
      (a.jet.sizes (2^i*h) Y Y.factorial) where
  preserves := a.preserves
  commute := a.commute
  small := a.smooth W
  rat := a.rational W
  left := a.small Y
  right := a.rat Y
  leftChange d r x y hx hy := by
    have h₁ := pull_smooth (a := d) (r := r) hc hh hx
    exact pack_smooth (ha.smooth_mul (ha.smooth_inv h₁) hy)
      (by unfold correctedSize at hz; dsimp only at hz; omega)
  rightChange d r x y hx hy := by
    have h₁ := pull_rational (a := d) (r := r) (C := L') hx
    exact pack_increase (ha.rational_mul hy (ha.rational_inv h₁))
      (by unfold correctedSize at hz; dsimp only at hz; omega)

end Plane
end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
