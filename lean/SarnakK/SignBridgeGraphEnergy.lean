module

public import SarnakK.RaisingBridgeGraphSlide
public import SarnakK.RaisingBridgeNilReduction

/-!
# Density of the unweighted graph of a specific retained family
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {i u k H N J D : ℕ}
    {A : BallSupply K} {B L X θ C M δ β c : ℝ} {P : Finset (𝓞 K)}

def edges (L X θ : ℝ) (H Q : ℕ) (R : Finset (𝓞 K)) {Z : Finset (𝓞 K)}
    (F : ↥Z → 𝓞 K → ℂ) :=
  graph (windowPull (annulus K (4*L) (X/Q)) R 1 F)
    labelPrime (θ*((H:ℝ)^dK/(Q:ℝ)^dK))

set_option maxHeartbeats 1300000 in
theorem dense_count (g : SlideGeometry e B N) (hL : 0 < L) (hX : 0 < X)
    (ht : 0 ≤ θ) (hd : 0 ≤ δ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hgeom : ∀ z ∈ annulus K L X, ∀ v ∈ cube e H, z+v ∈ annulus K (2*L) X)
    (hcard : ((annulus K (2*L) X).card:ℝ) ≤ C*X^dK)
    (hu : ∀ f ∈ S, ∀ x, ‖f x‖ ≤ 1)
    (hp : P ⊆ A.T (2^i)) (hn : P.Nonempty) (hi : i ≠ u)
    (hh : 2^u ≤ H) (J : ℕ) (hm : 0 < smoothMass A (stripBump A u) u)
    (hsmooth : realMass (A.T (2^u)) ≤ 2*smoothMass A (stripBump A u) u)
    (hbot : harmonicMoment (annulus K (4*(2^J*L))
      (X/((2^i : ℕ) : ℝ)^J/((2^u : ℕ) : ℝ))) (fun _ => 1) ≤ M)
    (hdiag : 1 ≤ θ * (A.T (2^u)).card)
    (hθ : 9*(M*(4*L)^dK)*(1+C)*(1+(4*B+1)^dK)*θ ≤ δ^2)
    (herr : MarkDeletion e S k H N L X θ P (A.T (2^u)) J (2^u))
    {Z : Finset (𝓞 K)} (hz : Z ⊆ annulus K L X) (hs : SeparatedCentres Z (N*H))
    {F : ↥Z → 𝓞 K → ℂ} (hf : ∀ z, LocalCut e S k H z.val (F z))
    (hgood : δ * X^dK < ∑ z, ‖∑ n ∈ annulus K (2*L) X,
      markedSignal A P J u n * F z n‖) :
    θ * X^dK * ((A.T (2^u)).card:ℝ)^2 <
      (edges L X θ H (2^u) (A.T (2^u)) F).card * (H:ℝ)^dK := by
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hh
  have hB := g.pos
  let Q : ℕ := 2^u
  let τ := θ*((H:ℝ)^dK/(Q:ℝ)^dK)
  have hν := ordered_first_count (Y := X/Q) hL (by unfold Q; positivity) hp hn J
    (M := M) (by rw [div_right_comm]; exact hbot)
  rw [div_pow] at hν
  have h := g.graph_energy hL hgeom hu hz hs hf hp hi hh J hm
    (show 0 ≤ τ by unfold τ; positivity)
  dsimp only at h
  rw [mul_pow (4*B+1),div_pow] at h
  by_contra! hg
  exact hgood.not_ge (graph_budget (by positivity) (by positivity) (by positivity) hm
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity) (by positivity)
    hC ht hd hdiag (g.packing hH hgeom hcard hz hs)
    (herr Z hz hs F hf) hg hν (smooth_count hsmooth) hθ h)

end SarnakK.PrimeTransfer.MarkGraph
