module

public import SarnakK.RaisingBridgeGraphRate
public import SarnakK.RaisingBridgeGraphSlide

/-!
# Quantitative graph reduction for the top cells

The required diameter constant is fixed before the number of
half-space cuts and the tolerance. The error and the graph use
the same small threshold and the same separated family.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

def TowerDeletion (A : BallSupply K) (e : Coordinates K)
    (S : Set (𝓞 K → ℂ)) : Prop :=
  ∀ a b B J : ℕ, 0 < a → 1 < b → b ≤ B → 2 ≤ J → ∀ L : ℝ, 1 < L →
    ∀ β c, SlideGeometry e β c →
    ∀ k : ℕ → ℕ, TowerBound k → ∀ θ : ℕ → ℝ, (∀ m, 0 < θ m) →
    RealTowerBound (fun m => (θ m)⁻¹) →
    ∃ T : ℕ → ℕ, TowerBound T ∧ ∀ m : ℕ, ∀ X : ℝ, (T m : ℝ) ≤ X →
    ∀ i u H : ℕ, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
        MarkDeletion e S (k m) H c L X (θ m) P (A.T (2^u)) J (2^u)

def TowerNoDense (A : BallSupply K) (e : Coordinates K)
    (S : Set (𝓞 K → ℂ)) : Prop :=
  ∀ a : ℕ, 0 < a → ∃ b : ℕ, 1 < b ∧ ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J →
    ∀ L : ℝ, 1 < L → ∃ β c, SlideGeometry e β c ∧
    ∀ k : ℕ → ℕ, TowerBound k → ∀ θ : ℕ → ℝ, (∀ m, 0 < θ m) →
    RealTowerBound (fun m => (θ m)⁻¹) →
    ∃ T : ℕ → ℕ, TowerBound T ∧ ∀ m : ℕ, ∀ X : ℝ, (T m : ℝ) ≤ X →
    ∀ i u H : ℕ, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
        ¬DenseOverlaps e S (k m) H c L X (θ m)
          (level P (smoothMark A (stripBump A u) u) J) (A.T (2^u)) (2^u)

variable {A : BallSupply K} {e : Coordinates K} {S : Set (𝓞 K → ℂ)}

set_option maxHeartbeats 1800000 in
theorem TowerNoDense.smooth (h : TowerNoDense A e S) (del : TowerDeletion A e S)
    (ha : ThinBall A) (model : CutModel e S) : TowerSmoothMarkedDecay A e S := by
  intro a h₀
  obtain ⟨b,hb,hg⟩ := h a h₀
  refine ⟨b,hb,?_⟩
  intro B hB J hJ L hL k hk ε he be
  obtain ⟨β,c,g,hgraph⟩ := hg B hB J hJ L hL
  have hc := g.spacing
  have hβ := g.pos
  have hl := zero_lt_one.trans hL
  obtain ⟨M,hM,hroom⟩ := mark_room e hL B J
  obtain ⟨C,hC,hcard⟩ := annulus_card_bound e (2*L) (by linarith)
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hroom.and hcard)
  obtain ⟨N,hN⟩ := exists_nat_gt R
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 ha.enough
  let δ (m : ℕ) := (ε m/2)/(c:ℝ)^dK
  let D := 9*(M*(4*L)^dK)*(1+C)*(1+(4*β+1)^dK)
  have hd (m) : 0 < δ m := by have := he m; unfold δ; positivity
  obtain ⟨θ,ht,bt,hθ⟩ := graph_threshold hC (show 0 < D by unfold D; positivity)
    hd (slide_inv_bound he be _)
  have hk' := hk.add (TowerBound.const (2*dK))
  obtain ⟨T,hT,htt⟩ := hgraph _ hk' θ ht bt
  obtain ⟨U,hU,hu⟩ := del a b B J h₀ hb hB hJ L hL β c g _ hk' θ ht bt
  obtain ⟨V,hV,hv⟩ := bt
  have hv' := ((hV.add (TowerBound.const N₀)).add (TowerBound.const 1)).exp.exp
  refine ⟨_,((hT.add hU).add (TowerBound.const N)).add hv',?_⟩
  intro m X hx i u H hw hr P hp hm
  have htu : ((T m+U m+N:ℕ):ℝ) ≤ X :=
    (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans hx
  have hx' : ((2^(2^(V m+N₀+1):ℕ):ℕ):ℝ) ≤ X :=
    (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans hx
  have hle := hw.large_index hb hx'
  obtain ⟨hpos,hs,hcount⟩ := hN₀ u (by omega)
  have hdiag : 1 ≤ θ m * (A.T (2^u)).card := by
    have hh := ((hv m).trans (Nat.cast_le.mpr (show V m ≤ u by omega))).trans
      ((le_add_of_nonneg_right zero_le_one).trans hcount)
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ (ht m)).mp hh
  have hX (n : ℕ) (hn : n ≤ T m+U m+N) := (Nat.cast_le.mpr hn).trans htu
  obtain ⟨⟨hX',hlog,hroom'⟩,hcard'⟩ := hR X (hN.le.trans (hX N (by omega)))
  obtain ⟨hgeom,hbot⟩ := hroom' hw
  apply SpacedBound.slide model (lt_of_lt_of_le (by positivity) hw.long) hc hgeom
  exact g.spaced_of_sparse hl hX' (ht m).le (hd m).le hC.le hM.le hgeom hcard'
    model.unit hp (substantial_nonempty hm) (hw.separated hb hlog).ne hw.long J hpos hs
    hbot hdiag (hθ m).1 (hθ m).2 (hu m X (hX _ (by omega)) i u H hw hr P hp hm)
    (htt m X (hX _ (by omega)) i u H hw hr P hp hm)

theorem CutModel.tower_top_of_graph (model : CutModel e S) (ha : ThinBall A)
    (del : TowerDeletion A e S) (h : TowerNoDense A e S) : TowerTopCells A e S :=
  model.tower_top_of_smooth ha (h.smooth del ha model)

end SarnakK.PrimeTransfer
