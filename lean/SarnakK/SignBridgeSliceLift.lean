module

public import SarnakK.SignBridgeWeightLoss
public import SarnakK.SignBridgeSections
public import SarnakK.RowSignWeights
public import SarnakK.LatticeMean

/-!
# Each normalized slice average is controlled by a repeated torus sample
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

variable {e : Coordinates K} {p : 𝓞 K} {P D N : ℕ}
    [Fintype (LatticeClass p)] [Fintype (ModRing K (4*N))]

theorem SectionAt.lift_average (s : SectionAt e (principal p) D)
    (hN : 0 < N) (hD : 4*D ≤ N) (hP : 0 < P)
    (hp : 3/4 * (P:ℝ)^dK ≤ Ideal.absNorm (Ideal.span {p}))
    {C : ℝ} (hC : 0 < C) (n : ℕ) (f : 𝓞 K → ℂ)
    (hs : ((N:ℝ)/(C*P))^(dK*(n+2)) * sliceAverage (cube e N) p (n+1) f ≤
      restrictedCubeSum (cube e N) (List.replicate (n+1) (Ideal.span {p}).toAddSubgroup) f /
        (Ideal.absNorm (Ideal.span {p}) : ℝ)) :
    sliceAverage (cube e N) p (n+1) f ≤ normalization dK (n+1) C *
      mixed (List.replicate (n+1) (draw e (show 0 < 4*N by omega) (principal p)))
        (extendZero (cube e N) (reduceMod K (4*N)).toAddMonoidHom f) := by
  have hc := ideal_quotient_card (Ideal.span {p})
  have hp' : (P:ℝ)^dK ≤ 2 * Fintype.card (LatticeClass p) := by
    rw [hc]
    linarith only [hp,show 0 ≤ (P:ℝ)^dK by positivity]
  rw [← hc] at hs
  have hw := s.step_weight hN hD hp'
  have ht := (s.anchors (show 0 < 4*N by omega) (show 2*N+4*D ≤ 4*N by omega)).repeated
    (preservesDiff_cube e (by omega)) f (n+1)
  rw [principal_kernel,card_modRing,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (normalization_pos _ _ hC).le)
  exact normalize dK (n+1) (by positivity) (by positivity) (by positivity) hC
    (sliceAverage_nonneg _ _ n f) hp' hw hs

end SarnakK.DifferenceLaw
