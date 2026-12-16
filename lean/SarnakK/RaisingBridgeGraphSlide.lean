module

public import SarnakK.RaisingBridgeGraphEnergy
public import SarnakK.RaisingBridgeGraphBudget
public import SarnakK.RaisingBridgePruning
public import SarnakK.RaisingBridgeOpenMoment

/-!
# Producing a dense graph from failure of the sliding estimate

Every selected centre has a large correlation. The overlaps
themselves contain no arithmetic weights. The discrepancy bound
is required only after the second family has been opened.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Overlap

def MarkDeletion (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (k H c : ℕ)
    (L X θ : ℝ) (P R : Finset (𝓞 K)) (J Q : ℕ) : Prop :=
  ∀ Z ⊆ annulus K L X, SeparatedCentres Z (c*H) →
    ∀ F : ↥Z → 𝓞 K → ℂ, (∀ z, LocalCut e S k H z.val (F z)) →
      totalMarkError (annulus K (4*L) (X/Q)) R P J F ≤
        θ*(X^dK/(Q:ℝ)^dK)*(R.card:ℝ)^2

def DenseOverlaps (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (k H c : ℕ)
    (L X θ : ℝ) (f : 𝓞 K → ℂ) (R : Finset (𝓞 K)) (Q : ℕ) : Prop :=
  ∃ Z ⊆ annulus K L X, SeparatedCentres Z (c*H) ∧
    ∃ F : ↥Z → 𝓞 K → ℂ, (∀ z, LocalCut e S k H z.val (F z)) ∧
      (∀ z, θ * (H:ℝ)^dK ≤ ‖∑ n ∈ annulus K (2*L) X, f n * F z n‖) ∧
      θ*X^dK*(R.card:ℝ)^2 <
        (graph (windowPull (annulus K (4*L) (X/Q)) R 1 F)
          labelPrime (θ*((H:ℝ)^dK/(Q:ℝ)^dK))).card * (H:ℝ)^dK

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {i u k H c : ℕ}
    {A : BallSupply K} {B L X θ C M δ : ℝ} {P : Finset (𝓞 K)}
    {w : ContDiffBump (1 : mixedEmbedding.mixedSpace K)}

set_option maxHeartbeats 2000000 in
theorem SlideGeometry.spaced_of_sparse (g : SlideGeometry e B c) (hL : 0 < L)
    (hX : 0 < X) (ht : 0 ≤ θ) (hd : 0 ≤ δ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hgeom : ∀ z ∈ annulus K L X, ∀ v ∈ cube e H, z+v ∈ annulus K (2*L) X)
    (hcard : ((annulus K (2*L) X).card:ℝ) ≤ C*X^dK)
    (hu : ∀ f ∈ S, ∀ x, ‖f x‖ ≤ 1)
    (hp : P ⊆ A.T (2^i)) (hn : P.Nonempty) (hi : i ≠ u)
    (hh : 2^u ≤ H) (J : ℕ) (hm : 0 < smoothMass A w u)
    (hsmooth : realMass (A.T (2^u)) ≤ 2*smoothMass A w u)
    (hbot : harmonicMoment (annulus K (4*(2^J*L))
      (X/((2^i : ℕ) : ℝ)^J/((2^u : ℕ) : ℝ))) (fun _ => 1) ≤ M)
    (hdiag : 1 ≤ θ * (A.T (2^u)).card)
    (hθ : θ*C ≤ δ/2)
    (hθ' : 9*(M*(4*L)^dK)*(1+C)*(1+(4*B+1)^dK)*θ ≤ (δ/2)^2)
    (herr : MarkDeletion e S k H c L X θ P (A.T (2^u)) J (2^u))
    (hsparse : ¬DenseOverlaps e S k H c L X θ
      (level P (smoothMark A w u) J) (A.T (2^u)) (2^u)) :
    SpacedBound e S k (level P (smoothMark A w u) J) L X H c δ := by
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hh
  have hB := g.pos
  refine g.prune hH hX ht hgeom hcard hθ ?_
  intro Z hz hs F hf hgood
  let Q : ℕ := 2^u
  let τ := θ*((H:ℝ)^dK/(Q:ℝ)^dK)
  let T := annulus K (4*L) (X/Q)
  let R := A.T Q
  have hg : (graph (windowPull T R 1 F) labelPrime τ).card * (H:ℝ)^dK ≤
      θ*X^dK*(R.card:ℝ)^2 :=
    le_of_not_gt fun h => hsparse ⟨Z,hz,hs,F,hf,hgood,h⟩
  have hν := ordered_first_count (Y := X/Q) hL (by unfold Q; positivity) hp hn J
    (M := M) (by rw [div_right_comm]; exact hbot)
  rw [div_pow] at hν
  have h := g.graph_energy hL hgeom hu hz hs hf hp hi hh J hm
    (show 0 ≤ τ by unfold τ; positivity)
  dsimp only at h
  rw [mul_pow (4*B+1),div_pow] at h
  exact graph_budget (by positivity) (by positivity) (by positivity) hm
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity) (by positivity)
    hC ht (by positivity) hdiag (g.packing hH hgeom hcard hz hs)
    (herr Z hz hs F hf) hg hν (smooth_count hsmooth) hθ' h

end SarnakK.PrimeTransfer
