module

public import SarnakK.MixedKKaiUnweight

/-!
# Extracting a single unweighted Type II lattice pairing
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open Hecke IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "IdlK" => Ideal (𝓞 K)

variable {N k : ℕ}

variable {e : Coordinates K} {W : 𝓞 K → ℂ} {I J T D : Ideal (𝓞 K)}
  {a b u ε : 𝓞 K} {E U : Finset (𝓞 K)} {L : ℝ} {j : ℕ}

theorem strip_bound (ha : Balanced L I T a) (hb : Balanced L J T b)
    (hc : GramCover e N a b T E U) (hp : Packed e N)
    (h : ∀ x ∈ centredBox e N, (Ideal.span {x}).absNorm ≤ ceilingNorm K N)
    (hi : splitAt K N < I.absNorm) (hj : splitAt K N < J.absNorm)
    (hL : 0 ≤ Real.log (N:ℝ)) (he : (E.card:ℝ) ≤ Real.log (N:ℝ)^k)
    {δ : ℝ} (hd : 0 ≤ δ)
    (hs : ∀ j : ℕ, ∀ ε ∈ E, ‖stripSum e N W a b T U j ε‖ * weight I / boxSize e N ≤ δ) :
    gramScale e N W I J ≤ Real.log (N:ℝ)^(k+1) * δ := by
  let B := boxSize e N
  let R := Real.log (N:ℝ)
  have hB := boxSize_pos e N
  have hI := positive_weight ha.ne_zero
  have hJ := positive_weight hb.ne_zero
  have hrow (j : ℕ) :
      ‖∑ ε ∈ E, stripSum e N W a b T U j ε‖ ≤ R^k * (δ * B / weight I) := by
    have hi' (ε : 𝓞 K) (hε : ε ∈ E) :
        ‖stripSum e N W a b T U j ε‖ ≤ δ * B / weight I :=
      (le_div_iff₀ hI).mpr ((div_le_iff₀ hB).mp (hs _ _ hε))
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum hi').trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right he (div_nonneg (mul_nonneg hd hB.le) hI.le)
  have hgram : ‖gram e N W I J‖ ≤ (R * B / weight J) * (R^k * (δ * B / weight I)) := by
    rw [unweight ha hb hc hp h hi hj]
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum
      (fun j _ => hrow (max (splitAt K N) j))).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]
    exact mul_le_mul_of_nonneg_right
      (Nat.floor_le (div_nonneg (mul_nonneg hL hB.le) hJ.le))
      (mul_nonneg (pow_nonneg hL _) (div_nonneg (mul_nonneg hd hB.le) hI.le))
  rw [gramScale,div_le_iff₀ (pow_pos hB _)]
  refine (mul_le_mul_of_nonneg_right hgram (mul_pos hI hJ).le).trans_eq ?_
  unfold B R
  rw [pow_succ]
  field_simp

theorem one_strip (ha : Balanced L I T a) (hb : Balanced L J T b)
    (hc : GramCover e N a b T E U) (hp : Packed e N)
    (h : ∀ x ∈ centredBox e N, (Ideal.span {x}).absNorm ≤ ceilingNorm K N)
    (hL : 0 ≤ Real.log (N:ℝ)) (he : (E.card:ℝ) ≤ Real.log (N:ℝ)^k)
    {v : ℝ} (hg : Real.log (N:ℝ)^(k+1) * saving N v < gramScale e N W I J) :
    ∃ j : ℕ, ∃ ε ∈ E, saving N v < ‖stripSum e N W a b T U j ε‖ * weight I / boxSize e N := by
  have hpos := (mul_nonneg (pow_nonneg hL _) (saving_pos N v).le).trans_lt hg
  obtain ⟨hi,hj,_⟩ := exists_factor hpos
  by_contra! hn
  exact hg.not_ge (strip_bound ha hb hc hp h hi hj hL he (saving_pos N v).le hn)

end SarnakK.PrimeClasses.Kai.Vaughan
