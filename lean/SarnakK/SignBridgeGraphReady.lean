module

public import SarnakK.SignBridgeGraphRich
public import SarnakK.SignBridgeGraphSelect

/-!
# Combining arithmetic and geometric estimates for centred periodic test families
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

/-- Parameters fixed uniformly before the family of trajectories is chosen.
The spacing multiplier N and capacity B come from the fixed integral basis. -/
structure Ready (e : Coordinates K) (A : BallSupply K) (P : Finset (𝓞 K))
    (J i u H N : ℕ) (L X β B C M δ θ : ℝ) : Prop where
  geom : SlideGeometry e B N
  outer : 0 < X
  width : 0 < L
  radius : 0 ≤ β
  budget : 0 < C
  moment : 0 ≤ M
  loss : 0 ≤ δ
  threshold : 0 < θ
  inside : ∀ z ∈ annulus K L X, ∀ n, n-z ∈ centredBox e (β*H) → n ∈ annulus K (2*L) X
  plus : ∀ z ∈ annulus K (2*L) X, ∀ v ∈ cube e (enlargement β*H),
    z+v ∈ annulus K (2*(2*L)) X
  cap : ((annulus K (2*(2*L)) X).card:ℝ) ≤ C*X^dK
  primary : P ⊆ A.T (2^i)
  nonempty : P.Nonempty
  ordered : i ≠ u
  side : 2^u ≤ H
  positive : 0 < smoothMass A (stripBump A u) u
  smooth : realMass (A.T (2^u)) ≤ 2*smoothMass A (stripBump A u) u
  first : harmonicMoment (annulus K (4*(2^J*(2*L)))
    (X/((2^i : ℕ) : ℝ)^J/((2^u : ℕ) : ℝ))) (fun _ => 1) ≤ M
  diagonal : 1 ≤ θ * (A.T (2^u)).card
  cost : 9*(M*(4*(2*L))^dK)*(1+C)*(1+(4*B+1)^dK)*θ ≤ δ^2
  short : 2*(2*((2^u:ℕ):ℝ))*(B*(enlargement β*H : ℕ)) < X/(2*L)

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {i u k H N J D : ℕ}
    {A : BallSupply K} {B L X θ C M δ β c : ℝ} {P : Finset (𝓞 K)}

theorem Ready.rich (h : Ready e A P J i u H N L X β B C M δ θ)
    (hu : ∀ f ∈ S, ∀ x, ‖f x‖ ≤ 1)
    (herr : MarkDeletion e S k (enlargement β*H) N (2*L) X θ P (A.T (2^u)) J (2^u))
    {Z : Finset (𝓞 K)} (hz : Z ⊆ annulus K (2*L) X)
    (hs : SeparatedCentres Z (N*(enlargement β*H)))
    {F : ↥Z → 𝓞 K → ℂ} (hf : ∀ z, LocalCut e S k (enlargement β*H) z.val (F z))
    (hgood : δ * X^dK < ∑ z, ‖∑ n ∈ annulus K (2*(2*L)) X,
      markedSignal A P J u n * F z n‖) :
    Rich Z (A.T (2^u)) (edges (2*L) X θ (enlargement β*H) (2^u) (A.T (2^u)) F)
      F (enlargement β*H) (2^u) N (2*L) X B C θ := by
  have hh := h.side.trans (Nat.le_mul_of_pos_left _ (enlargement_pos β))
  have hq : 0 < (2:ℕ)^u := by positivity
  exact rich_of_dense h.geom hq hh h.short hz hs hf
    (h.geom.packing (hq.trans_le hh) h.plus h.cap hz hs)
    (dense_count h.geom (mul_pos (by norm_num) h.width) h.outer h.threshold.le h.loss
      h.budget.le h.moment h.plus h.cap hu h.primary h.nonempty h.ordered hh J h.positive
      h.smooth h.first h.diagonal h.cost herr hz hs hf hgood)

end SarnakK.PrimeTransfer.MarkGraph
