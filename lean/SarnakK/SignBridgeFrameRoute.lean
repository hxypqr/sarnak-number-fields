module

public import SarnakK.SignBridgeFramePass
public import SarnakK.SignBridgeRoutes

/-!
# The complete finite route from the common Gram placement

Cut and width monotonicity put every intermediate test into the
largest dictionaries, including the residual after subtraction.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {Ω T F : Finset (𝓞 K)}
    {U : BallSupply K} {L L' a Y b c M ε : ℝ} {k i h g H ℓ m : ℕ}
    {W : Fin 4 → Set (Space Ω)} {long : ℝ → Prop}

set_option maxHeartbeats 1400000 in
theorem Frame.route
    (f : Frame e S Ω T (U.T (2^i)) (U.T (2^(i-ℓ))) F (returnCuts K k m) h g
      (2^i*h) H L' Y (residualCost c b m) M ε W)
    (ws : WindowFamily e S Ω T F (returnCuts K k m) h H L' Y M)
    (p : Ready e S U k m i h g L a Y b c ε)
    (hL : 1 < L) (ha : 1 < a) (hY : 0 < Y)
    (hw : returnWidth L a m ≤ L')
    (hb : 0 < b) (hc : 1 ≤ c)
    (hh : 0 < h) (hH : 0 < H) (heq : 2^i*h = 2^(i-ℓ)*H)
    (hl : Accepts Ω T (cutMesh e S (returnCuts K k m) L' Y H)
      (residualCost c b m) long) :
    ∃ R : Route Ω T F long M ε (residualCost c b m) m W,
      cutMesh e S k L Y h ⊆ R.D 0 ∧ b ≤ R.a 0 := by
  let D j := cutMesh e S (returnCuts K k j) (returnWidth L a j) Y h
  have hw' := returnWidth_mono (zero_lt_one.trans hL) ha
  have hk := returnCuts_mono K k
  have hs (j : ℕ) (hj : j ≤ m) : Supported (D j) F :=
    ws.level.restrict (cutMesh_mono (zero_lt_one.trans (returnWidth_large hL ha j))
      ((hw' hj).trans hw) hY.le (hk hj)) (Finset.Subset.refl _)
  have hstep (j : ℕ) (hj : j < m) : Nonempty (Passage Ω (U.T (2^i))
      (U.T (2^(i-ℓ))) T F f.active (D j) (D (j+1)) long
      (residualCost c b j) (residualCost c b (j+1)) ε (residualCost c b m) W) := by
    obtain ⟨r⟩ := p j hj
    have h₁ := (hw' hj).trans hw
    have h₂ := hk hj
    rw [returnWidth_succ] at h₁
    rw [returnCuts_succ] at h₂
    change Nonempty (Passage _ _ _ _ _ _ _ (cutMesh e S (returnCuts K k (j+1))
      (returnWidth L a (j+1)) Y h) _ _ _ _ _ _)
    rw [returnWidth_succ,returnCuts_succ,← paired_cost]
    exact ⟨f.passage r (returnWidth_large hL ha j) ha hY h₁ h₂
      (by unfold residualCost; positivity) hc (paired_budget hc hb hj).2 hh hH heq ws.larger hl⟩
  let R : Route Ω T F long M ε (residualCost c b m) m W :=
    ⟨_,_,_,D,residualCost c b,f.layers,f.cost,hs,fun j hj => (hstep j hj).some⟩
  exact ⟨R,by simp [R,D,returnWidth,returnCuts],by simp [R,residualCost]⟩

theorem cells_mono {L R : ℝ} (hl : 0 < L) (hr : L ≤ R) (hY : 0 < Y) :
    cells e L Y h ⊆ cells e R Y h := by
  refine cells_inside ?_
  intro y v
  have hs : annulus K (2*L) Y ⊆ annulus K (2*R) Y :=
    annulus_widen (by positivity) (by linarith) hY.le
  exact cell_at (L := R) (Y := Y) ⟨y.val,hs y.property⟩ v

end SarnakK.WeightedDescent.Harmonic
