module

public import SarnakK.RaisingBridgeSmoothMark
public import SarnakK.RaisingBridgeMarkMoment

/-!
# Stability of the normalized mark under smoothing

Removing a fraction of the reciprocal mass incurs at most twice
that fraction in the sum of the absolute coefficient errors. This
controls the full marked sequence in the harmonic first moment.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke
local notation "V" => mixedEmbedding.mixedSpace K

variable {A : BallSupply K} {w : ContDiffBump (1 : mixedEmbedding.mixedSpace K)} {i u : ℕ}

def markError (A : BallSupply K) (w : ContDiffBump (1 : V)) (u : ℕ) (q : 𝓞 K) :=
  (realMass (A.T (2^u)))⁻¹ - smoothWeight w u q / smoothMass A w u

theorem weight_difference (A : BallSupply K) (w : ContDiffBump (1 : V)) (u : ℕ)
    (x : 𝓞 K) : orderedMass (A.T (2^u)) 1 x - smoothMark A w u x =
      weightedMark (A.T (2^u)) (markError A w u) x := by
  rw [orderedMass_one_eq_weightedMark,smoothMark,weightedMark,weightedMark,weightedMark,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split <;> simp [markError]

theorem smooth_error_atom {M N a : ℝ} (hn : 0 < N) (hm : N ≤ M) (ha : 0 ≤ a)
    (ha' : a ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    |M⁻¹ - a/N| / t ≤ (1/t)/M + (a/t)/N - 2*((a/t)/M) := by
  have h₁ := div_le_div_of_nonneg_right ha' (hn.le.trans hm)
  have h₂ := div_le_div_of_nonneg_left ha hn hm
  have h : |M⁻¹-a/N| ≤ 1/M + a/N - 2*(a/M) := by
    rw [← one_div,abs_le]
    constructor <;> linarith only [h₁,h₂]
  exact (div_le_div_of_nonneg_right h ht).trans_eq (by ring)

set_option maxHeartbeats 850000 in
theorem smooth_error_sum {δ : ℝ} (hs : 0 < smoothMass A w u)
    (hm : realMass (A.T (2^u)) - smoothMass A w u ≤ δ * realMass (A.T (2^u))) :
    ∑ q ∈ A.T (2^u), |markError A w u q| / ‖normN q‖ ≤ 2*δ := by
  let Q := A.T (2^u)
  let M := realMass Q
  let N := smoothMass A w u
  let f := smoothWeight w u
  have h₀ := (smoothMass_bounds A w u).2
  have hM : 0 < M := hs.trans_le h₀
  have hN : 0 < N := hs
  calc
    _ ≤ ∑ q ∈ Q, ((1/‖normN q‖)/M + (f q/‖normN q‖)/N - 2*((f q/‖normN q‖)/M)) :=
      Finset.sum_le_sum fun q _ => smooth_error_atom hs h₀ (smoothWeight_bounds w u q).1
        (smoothWeight_bounds w u q).2 _ (norm_nonneg _)
    _ = M/M + N/N - 2*(N/M) := by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
        ← Finset.sum_div,← Finset.sum_div,← Finset.sum_div]
      rfl
    _ ≤ _ := by
      rw [div_self hM.ne',div_self hN.ne']
      have ht : (M-N)/M ≤ δ := (div_le_iff₀ hM).mpr hm
      rw [sub_div,div_self hM.ne'] at ht
      linarith only [ht]

set_option maxHeartbeats 1000000 in
theorem smooth_error_harmonic {L X δ : ℝ} (hL : 0 < L) {P : Finset (𝓞 K)}
    (hp : P ⊆ A.T (2^i)) (hn : P.Nonempty) (hi : i < u) (j : ℕ)
    (hs : 0 < smoothMass A w u)
    (hm : realMass (A.T (2^u)) - smoothMass A w u ≤ δ * realMass (A.T (2^u))) :
    ∑ x ∈ annulus K (2*L) X,
        ‖level P (orderedMass (A.T (2^u)) 1) j x - level P (smoothMark A w u) j x‖ /
          ‖normN x‖ ≤
      2*δ * harmonicMoment (annulus K (4*(2^j*L))
        (X/((2^i : ℕ) : ℝ)^j/((2^u : ℕ) : ℝ))) (fun _ => 1) := by
  have hb := weighted_mass_annulus (X := X) hL hp hn hi (markError A w u) j
  refine le_trans ?_ (hb.trans (mul_le_mul_of_nonneg_right (smooth_error_sum hs hm)
    (Finset.sum_nonneg fun _ _ => by positivity)))
  refine Finset.sum_le_sum fun x _ => div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  rw [level,level,← sub_mul,← mul_sub,weight_difference,mul_assoc,norm_mul,
    Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_weight_le_one _ _)

end SarnakK.PrimeTransfer
