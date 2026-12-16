module

public import SarnakK.SignBridgeCutSample
public import SarnakK.SignBridgeAccept
public import SarnakK.SignBridgeRange
public import SarnakK.RaisingBridgeReturns

/-!
# An arithmetic lifting step before choosing the carrier

The lower side is dyadic. Its logarithm may be quadratic in the
index of the prime band. Only the one-cube inverse estimate is
imposed in this range. Small sampling errors and the diagonal
energy bound are supplied by cardinality growth.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

def BandApproximation (e : Coordinates K) (S : Set (𝓞 K → ℂ)) : Prop :=
  ∀ (U : BallSupply K) (k : ℕ), 2*dK ≤ k → ∀ t : ℝ, 0 < t →
  ∀ᶠ i : ℕ in atTop, ∀ h : ℕ, (∃ m : ℕ, h = 2^m) →
    2^i*(i+1)^7 ≤ h → h ≤ 2^((i+1)^2) →
    CutApproximation e S k k (U.T (2^i)) (2^i*h) t

structure PairScale (i h g : ℕ) : Prop where
  small : 0 < g
  side : h = 2^i*g
  power : ∃ m : ℕ, h = 2^m
  cap : h ≤ 2^((i+1)^2)
  long : 2^i*(i+1)^7 ≤ h
  words : ∃ j : ℕ, i ≤ j ∧ ((j:ℝ)+1)^7 ≤ ((2^i:ℕ):ℝ) ∧
    ((j:ℝ)+1)^7 ≤ h ∧ Real.log h ≤ 4*((j:ℝ)+1)

theorem PairScale.lower {i h g : ℕ} (s : PairScale i h g) : (i+1)^7 ≤ h := by
  obtain ⟨j,hj,_,hl,_⟩ := s.words
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right hj 1) 7).trans (by exact_mod_cast hl)

structure Prepared (e : Coordinates K) (S : Set (𝓞 K → ℂ))
    (U : BallSupply K) (k i h g : ℕ) (L a Y A c ε : ℝ) where
  R : ℝ
  η : ℝ
  nonneg : 0 ≤ R
  precision : 0 ≤ η
  small : η ≤ 1
  budget : 4 * η * (c*A*R) + 6 * η ≤ ε
  diagonal : 2 * (c*A*R)^2 ≤ η * (U.T (2^i)).card
  win : AtomWindow (cutMesh e S k L Y h) R
  upper : AtomWindow (cutMesh e S (k+2*dK) (a^3*L) Y (2^i*h)) R
  lower : AtomWindow (cutMesh e S (k+2*dK) (a^3*L) Y g) R
  shrink : ∀ p ∈ U.T (2^i), ∀ X ∈ cutMesh e S k L Y h,
    WaveCost (cutMesh e S (k+2*dK) (a^3*L) Y g) c (primePull p X)
  pull : ∀ {n h' : ℕ}, 0 < n → 0 < h' → 2^i*h = n*h' →
    ∀ p ∈ U.T n, ∀ X ∈ cutMesh e S (k+2*dK) (a^3*L) Y (2^i*h),
    WaveCost (cutMesh e S (k+2*dK+2*dK) (a^3*(a^3*L)) Y h') c (primePull p X)
  sample : ∀ X, WaveCost (cutMesh e S k L Y h) A X →
    HasSample (U.T (2^i)) (cutMesh e S k L Y h) upper X A (c*A) η

theorem paired_precision (U : BallSupply K) {ε G : ℝ} (he : 0 < ε) (hG : 0 ≤ G) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 4 * η * G + 6 * η ≤ ε ∧
    ∀ᶠ i : ℕ in atTop, 2 * G^2 ≤ η * (U.T (2^i)).card := by
  let η := min 1 (ε/(4*G+6))
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,min_le_left _ _,?_,?_⟩
  · have hh := (le_div_iff₀ (by positivity : 0 < 4*G+6)).mp
      (show η ≤ ε/(4*G+6) from min_le_right _ _)
    linarith only [hh]
  filter_upwards [many_auxiliary U.lower,eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*G^2/η))] with i hi hp hs
  have hl : i ≤ i^3 := le_self_pow₀ hp (by decide)
  rw [mul_comm η,← div_le_iff₀ hη]
  exact hs.trans (Nat.cast_le.mpr (hl.trans hi))

end SarnakK.WeightedDescent.Harmonic
