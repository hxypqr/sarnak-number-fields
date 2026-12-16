module

public import SarnakK.CharBridgeArchUnit
public import SarnakK.CharBridgeGammaProfile

/-! # Local Mellin and angular parameters bounded by the test height -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K


namespace InfinityType

def radial (v : InfinitePlace K) : V :=
  if h : v.IsReal then
    (Pi.single ⟨v,h⟩ (1:ℝ),0)
  else
    (0,Pi.single ⟨v,InfinitePlace.not_isReal_iff_isComplex.mp h⟩ (1:ℂ))

def rotation (v : InfinitePlace K) (h : v.IsComplex) : V :=
  (0,Pi.single ⟨v,h⟩ Complex.I)

/-- Standard local frequency convention. A positive real scalar has absolute
value squared at a complex place, and the angular parameter is integral.
A real sign enters the Gamma product only through its parity. -/
def Parameters (P : InfinityType K) (χ : HeckeCharacter K) : Prop :=
  (∀ v, HasFrequency χ (radial v) (v.mult * P.τ v)) ∧
    (∀ v (h : v.IsComplex), HasFrequency χ (rotation v h) (P.m v))

theorem Parameters.bound {χ : HeckeCharacter K} {M : ℝ} {b : ℕ} {φ : V → ℂ}
    {P : InfinityType K} (h : P.Parameters χ) (hr : MatchesRay b φ χ)
    (hm : 1 ≤ M) (hM : ArchHeight φ M) : P.Bounded M := by
  intro v
  have hv : ‖radial v‖ ≤ 1 := by
    unfold radial
    split <;> simp [Prod.norm_mk,Pi.norm_single]
  have he := (h.1 v).bound hv hr hM
  rw [abs_mul,Nat.abs_cast] at he
  have hd : (1:ℝ) ≤ v.mult := by exact_mod_cast (show 1 ≤ v.mult from InfinitePlace.mult_pos)
  refine ⟨(le_mul_of_one_le_left (abs_nonneg _) hd).trans he,?_⟩
  rw [offset, abs_of_nonneg (by split <;> positivity)]
  split
  · refine le_trans ?_ hm
    exact_mod_cast (show (P.m v).natAbs % 2 ≤ 1 by omega)
  next hn =>
    have hc := InfinitePlace.not_isReal_iff_isComplex.mp hn
    have hrot : ‖rotation v hc‖ ≤ 1 := by simp [rotation,Prod.norm_mk,Pi.norm_single]
    have h' := (h.2 v hc).bound hrot hr hM
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    linarith

end InfinityType

end SarnakK.Hecke