module

public import SarnakK.SignBridgeSliceLift
public import SarnakK.SignBridgeTorusMix

/-!
# Approximate concatenation on a prime cell with explicit losses
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

variable {e : Coordinates K} {D P N : ℕ} {T : Finset (𝓞 K)}

set_option maxHeartbeats 800000 in
theorem concat_raw (n : ℕ) (A : BallSupply K) (h : T ⊆ A.T P) (ht : T.Nonempty)
    [∀ p : ↥T, Fintype (LatticeClass p.val)]
    [Fintype (ModRing K (4*N))]
    (hN : 0 < N) (hD : 4*D ≤ N)
    (hr : ∀ p : ↥T, Nonempty (SectionAt e (principal p.val) D))
    (hp : ∀ p u : ↥T, p ≠ u →
      Nonempty (SectionAt e ((principal p.val).prod (principal u.val)) D))
    {C : ℝ} (hC : 0 < C) (f : 𝓞 K → ℂ) (hf : ∀ x ∈ cube e N, ‖f x‖ ≤ 1)
    (hs : ∀ p : ↥T, ((N:ℝ)/(C*P))^(dK*(n+2)) * sliceAverage (cube e N) p.val (n+1) f ≤
      restrictedCubeSum (cube e N) (List.replicate (n+1) (Ideal.span {p.val}).toAddSubgroup) f /
        (Ideal.absNorm (Ideal.span {p.val}) : ℝ)) :
    (𝔼 p : ↥T, sliceAverage (cube e N) p.val (n+1) f)^(2^cost (n+1)) ≤
      (normalization dK (n+1) C)^(2^cost (n+1)) *
      (complexBoxUniformity (cube e N) (rank (n+1)) f ^ (2^rank (n+1) : ℕ) +
        loss (n+1) * (2 * (slope dK * ((D:ℝ)/N)) + 1 / T.card)) := by
  have := ht.to_subtype
  have hq : 0 < 4*N := by omega
  let μ (p : ↥T) := draw e hq (principal p.val)
  let F := extendZero (cube e N) (reduceMod K (4*N)).toAddMonoidHom f
  have hl (p : ↥T) : sliceAverage (cube e N) p.val (n+1) f ≤
      normalization dK (n+1) C * mixed (List.replicate (n+1) (μ p)) F :=
    (hr p).some.lift_average hN hD ((A.full P _).mp (h p.property)).1
      (A.bounds P _ (h p.property)).2.1 hC n f (hs p)
  have hb : (𝔼 p : ↥T, sliceAverage (cube e N) p.val (n+1) f) ≤
      normalization dK (n+1) C * diagonal (uniform ↥T) μ (n+1) F := by
    rw [diagonal,uniform_avg,Finset.mul_expect]
    exact Finset.expect_le_expect fun p _ => hl p
  have hn : 0 ≤ 𝔼 p : ↥T, sliceAverage (cube e N) p.val (n+1) f :=
    Finset.expect_nonneg fun p _ => sliceAverage_nonneg _ _ _ _
  have hm : PairMix μ (2 * (slope dK * ((D:ℝ)/N))) :=
    draw_mix e hq hN (by omega) (by omega) _ hr hp
  have hu : UnitTest F := extendZero_norm_le f hf
  have ha := hm.diagonal_le (by unfold slope; positivity) hu n
  rw [toll,Fintype.card_coe] at ha
  refine (pow_le_pow_left₀ hn hb _).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left (ha.trans (add_le_add_left ?_ _))
    (pow_nonneg (normalization_pos _ _ hC).le _)
  rw [rank_succ,← add_assoc]
  exact complexPower_extendZero_le (preservesDiff_cube e (show 2*N ≤ 4*N by omega)) _ f

end SarnakK.DifferenceLaw
