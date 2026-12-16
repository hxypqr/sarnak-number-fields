module

public import SarnakK.HeckeBridgeSubgroupBounds

/-!
# Assembling the proper subgroup branch from tables on the projected groups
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

variable [IsIsometricSMul Gᵐᵒᵖ G] [∀ a, Fintype (PrimeAlphabet P a)]
    {C W Z q r z w l b count : ℕ} {δ : ℝ}

namespace SubgroupModel

/-- The single projected comparison table used for a normalized
subgroup. It contains no lifted tests or probe words. -/
abbrev Results (y : SubgroupModel F b) (P : Finset (𝓞 K)) [∀ a, Fintype (PrimeAlphabet P a)]
    (i h Q C u D W r Z z count : ℕ) (δ : ℝ) :=
  BaseList S y.T e P (2^i*h)
    (F.projectedSizes h (scaleCost dK s k Q C u D) (rationalBound s k Q u))
    (F.projectedSizes (2^i*h) W r) (y.V.projectedSizes h Z z) (ratio K i) δ count

def Accepts (y : SubgroupModel F b) (q l n v w : ℕ) :=
  ∀ g ∈ y.T.image, ((y.candidate q l).rebase g).Bounded (Tag.family (RationalFlag e s)) n k v w

def Detects (y : SubgroupModel F b) (L Q : ℕ) (g : 𝓞 K → G) :=
  ∃ ε ∈ S.paths, ∃ γ ∈ S.paths, ∃ f ∈ y.T.paths,
    (PositiveSmooth e L Q ε ∧ ε 0 = 1) ∧ PositiveRational e X Q γ ∧
    ∀ t, g t = ε t * y.ι (f t) * γ t

def entry (y : SubgroupModel F b) (ha : F.Arithmetic)
    (hc : InverseAt e (2^i) P C) (hh : s+1 ≤ h) (hD : h ≤ D*L)
    (hs : smoothThreshold s dK k (MarkWave.conjugateCost k s k) Q ≤ L)
    (hl : embeddingLip dK k s b C (scaleCost dK s k Q C u D) Z ≤ l)
    (hq : 0 < q) (hd : rationalBound s k Q u ∣ q) (hr : r ∣ q) (hz : z ∣ q)
    (hb : y.Accepts q l n v w)
    (t : y.Results P i h Q C u D W r Z z count δ) :
    ProjectedList S e (Tag.family (RationalFlag e s)) (F.Signals L Q) n k i h u v w
      (fun a => ‖X a‖ ≤ k) P where
  a := y.candidate q l
  graded := y.grades q l
  t := F.Restored h Q C u D
  p := F.projectedSizes h (scaleCost dK s k Q C u D) (rationalBound s k Q u)
  q := F.projectedSizes (2^i*h) W r
  r := y.V.projectedSizes h Z z
  scale := ha.rescaling hc (by omega) hD hs
  geo := y.bounds ha hc hh hl hq hd hr hz
  bound := δ
  count := count
  tab := t
  size j := hb _ (t.good j).inside

end SubgroupModel

variable {I : Type} [Fintype I] {U : Flag e S (d+1) k s} {m : I → ℕ}

theorem catalogue (y : ∀ j, SubgroupModel U (m j)) (ha : U.Arithmetic)
    (hc : InverseAt e (2^i) P C) (hh : s+1 ≤ h) (hD : h ≤ D*L)
    (hs : smoothThreshold s dK k (MarkWave.conjugateCost k s k) Q ≤ L)
    (hl : ∀ j, SubgroupModel.embeddingLip dK k s (m j) C (scaleCost dK s k Q C u D) Z ≤ l)
    (hq : 0 < q) (hd : rationalBound s k Q u ∣ q) (hr : r ∣ q) (hz : z ∣ q)
    (hb : ∀ j, (y j).Accepts q l n v w)
    (ht : ∀ j, Nonempty ((y j).Results P i h Q C u D W r Z z count δ))
    (hn : Fintype.card I * count ≤ v) (hδ : Fintype.card I * δ ≤ (u:ℝ)⁻¹)
    (hf : ∀ g, S.Signal e U.line L (shiftCost k s k) u g → ∃ j, (y j).Detects L Q g) :
    Nonempty (Catalogue S e (Tag.family (RationalFlag e s)) n k i h u v w L
      (MarkWave.conjugateCost k s k) U.line P) := by
  let J := fun j => (y j).entry ha hc hh hD hs (hl j) hq hd hr hz (hb j) (ht j).some
  refine ⟨catalogue_of_lists J (Nat.le_add_right _ _) ha.choose_reps
    (fun a => (hc a).1) U.constant ?_ ?_ ?_⟩
  · change ∑ _ : I, count ≤ v
    simpa using hn
  · change ∑ _ : I, δ ≤ (u:ℝ)⁻¹
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hδ
  intro g hg
  obtain ⟨j,hj⟩ := hf g hg
  exact ⟨j,hj⟩

end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
