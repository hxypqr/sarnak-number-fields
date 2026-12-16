module

public import SarnakK.RaisingBridgeArchRate
public import SarnakK.RaisingBridgeSecondWindow
public import SarnakK.ShortTransfer

/-! # One loss factor for both marked second moments -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

variable {d i u j : ℕ} {A : BallSupply K} {w : ContDiffBump (1 : mixedEmbedding.mixedSpace K)}
  {η : MulChar (labelRing K d) ℂ} {P : Finset (𝓞 K)} {F : 𝓞 K → ℂ}
  {L X Y : ℝ}

open Filter

theorem markSecond_sq (A : BallSupply K) (P : Finset (𝓞 K)) (j u : ℕ) :
    (markSecond A P j u)^2 = (1+j/realMass P)^j * (1+1/realMass (A.T (2^u))) := by
  rw [markSecond,Real.sq_sqrt]
  have hn (T : Finset (𝓞 K)) : 0 ≤ realMass T := by
    unfold realMass
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  have hP := hn P
  have hQ := hn (A.T (2^u))
  positivity

theorem markSecond_dominates (A : BallSupply K) (P : Finset (𝓞 K)) (j u : ℕ) :
    (1+j/realMass P)^j ≤ (markSecond A P j u)^2 := by
  rw [markSecond_sq]
  have hn (T : Finset (𝓞 K)) : 0 ≤ realMass T := by
    unfold realMass
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  have hP := hn P
  have hQ := hn (A.T (2^u))
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

theorem one_le_markSecond (A : BallSupply K) (P : Finset (𝓞 K)) (j u : ℕ) :
    1 ≤ markSecond A P j u := by
  have hp : 0 ≤ realMass P := by
    unfold realMass
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  have h := (one_le_pow₀ (show 1 ≤ 1+j/realMass P from le_add_of_nonneg_right
    (by positivity))).trans (markSecond_dominates A P j u)
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.sqrt_nonneg _) (by simpa using h)

structure MarkMoments (A : BallSupply K) (w : ContDiffBump (1:V))
    (P : Finset (𝓞 K)) (j u : ℕ) (L X Y N₂ N₁ N₀ : ℝ) : Prop where
  lower : (∑ m ∈ annulus K (2*(4*L)) Y, ‖orderedMass P j m‖^2) ≤
    N₂*(markSecond A P j u)^2*Y^dK
  upper : (∑ n ∈ annulus K (2*(2*(4*L))) X, ‖level P (smoothMark A w u) j n‖^2) ≤
    N₁*(markSecond A P j u)^2*X^dK
  sites : ((annulus K (2*(2*(4*L))) X).card:ℝ) ≤ N₀*X^dK

theorem mark_moments (e : Coordinates K) (hL : 1 < L) (B j : ℕ) :
    ∃ N₂ N₁ N₀ : ℝ, 0 < N₂ ∧ 0 < N₁ ∧ 0 < N₀ ∧
      ∀ᶠ X : ℝ in atTop, ∀ {a b i u h : ℕ}, 1 < b → MarkedWindow a b B j i u h X →
      ∀ A : BallSupply K, ∀ P ⊆ A.T (2^i), P.Nonempty →
      ∀ w : ContDiffBump (1:V), 0 < smoothMass A w u → realMass (A.T (2^u)) ≤ 2*smoothMass A w u →
      MarkMoments A w P j u L X (X / ((2^u:ℕ):ℝ)) N₂ N₁ N₀ := by
  have hl : 1 < 2*(4*L) := by linarith
  have hu : 1 < 2*(2*(4*L)) := by linarith
  obtain ⟨N₂,h₂,hlo⟩ := ordered_second_count e hl B j
  obtain ⟨N₁,h₁,hup⟩ := smooth_second_count e hu B j
  obtain ⟨N₀,h₀,hsite⟩ := annulus_card_bound e _ hu
  refine ⟨N₂,N₁,N₀,h₂,h₁,h₀,?_⟩
  filter_upwards [hlo,hup,hsite,eventually_gt_atTop (0:ℝ)] with X hn hm hs hx
  intro a b i u h hb hw A P hp hP w hW hw'
  refine ⟨?_,?_,hs⟩
  · exact (hn hw A P hp hP).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (markSecond_dominates A P j u) h₂.le) (by positivity))
  · rw [markSecond_sq,← mul_assoc N₁]
    exact hm hb hw A P hp hP w hW hw'

end SarnakK.PrimeTransfer
