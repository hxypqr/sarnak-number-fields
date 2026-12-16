module

public import SarnakK.HeckeBridgeFlagSmooth
public import SarnakK.HeckeBridgeCatalogueList

/-!
# The rescaling condition for rational flags and actual dyadic prime cells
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

def Signals (F : Flag e S d k s) (L Q : ℕ) : Sizes (𝓞 K → G) :=
  ⟨fun f => PositiveSmooth e L Q f ∧ f 0 = 1,PositiveRational e F.space.coord Q⟩

def Restored (F : Flag e S d k s) (h Q C u D : ℕ) : Sizes (𝓞 K → G) :=
  ⟨GridValues e F.space.coord h (scaleCost dK s k Q C u D),
    RationalPath F.space.coord (rationalBound s k Q u)⟩

def InverseAt (e : Coordinates K) (n : ℕ) (P : Finset (𝓞 K)) (C : ℕ) : Prop :=
  ∀ a : ↥P, a.val ≠ 0 ∧ ∀ x, (n:ℝ)*‖x‖ ≤ C * ‖timeMul e a.val x‖

theorem inverse_at (e : Coordinates K) :
    ∃ C : ℕ, ∀ {A : BallSupply K} {i} {ξ c : ℝ} {P}, A.Cell i ξ c P →
      InverseAt e (2^i) P C := by
  obtain ⟨C,hC,h⟩ := inverse_multiplier_bound e
  refine ⟨⌈C⌉₊,?_⟩
  intro A i ξ c P hp a
  have ha := (prime_sign (hp.prime _ a.property)).1
  exact ⟨ha,fun x => (h (by positivity : 0 < 2^i) ha
    (A.scaled _ _ (hp.1 a.property)) x).trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (norm_nonneg _))⟩

variable [IsIsometricSMul Gᵐᵒᵖ G] {C : ℕ}

theorem Arithmetic.rescaling (ha : F.Arithmetic)
    (hc : InverseAt e (2^i) P C) (hh : 0 < h) (hD : h ≤ D*L)
    (hl : smoothThreshold s dK k (MarkWave.conjugateCost k s k) Q ≤ L) :
    Rescaling S e P (2^i*h) u (fun a => ‖X a‖ ≤ k)
      (F.Signals L Q) (F.Restored h Q C u D) where
  smooth := by
    rintro q hq hu a r x y hy g hg ⟨hs,h0⟩ E he he'
    obtain ⟨hp,hi⟩ := hc a
    exact ha.rescale_smooth hl hD hq
      (pivot_bound hp (by positivity) hh (Nat.cast_nonneg _) hi x hu) hy hg hs h0 he he'
  rat q hq hu _ _ hz _ hg hr _ hR he := ha.rational hq hu hz hg hr hR he

end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
