module

public import SarnakK.TowerClipModel
public import SarnakK.MarkWaveTower
public import SarnakK.HeckeBridgeMatchedInput

/-!
# Transferring the terminal and directional estimates to clipped inputs
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter Topology MeasureTheory Hecke PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {A : BallSupply K}

open WeightedDescent.Harmonic
variable {k r h : ℕ}


theorem cutApproximation_nested {P : Finset (𝓞 K)} {t : ℝ} :
    CutApproximation e (clipped S r) k k P h t ↔ CutApproximation e S (r+k) (r+k) P h t := by
  have hr : cutRows e (clipped S r) k P h = cutRows e S (r+k) P h := by
    funext d z
    ext f
    simp only [cutRows,Set.mem_ofPred_eq,cutWord_nested]
  simp only [CutApproximation,cutWords_nested,hr]

theorem TowerCellCutApproximation.reindex (ha : TowerCellCutApproximation A e S) (r : ℕ) :
    TowerCellCutApproximation A e (clipped S r) := by
  intro k J hk hmin c t hc ht hc' ht'
  obtain ⟨T,hT,hcut⟩ := ha (fun m => r+k m) J ((TowerBound.const r).add hk)
    (fun m => (hmin m).trans (Nat.le_add_left _ _)) c t hc ht hc' ht'
  refine ⟨T,hT,?_⟩
  intro m i hi j hj P ξ h hp hd h₁ h₂
  exact cutApproximation_nested.mpr (hcut m i hi j hj hp hd h₁ h₂)

theorem terminal_reindex (hm : A.MatchedTerminal e S) (r : ℕ) :
    A.MatchedTerminal e (clipped S r) := by
  intro L hL D hD
  obtain ⟨B,J,hB,hJ,h⟩ := hm L hL D hD
  refine ⟨B,J,hB,hJ,?_⟩
  intro M R hM hR η hη hη' k hk
  simpa only [cutMesh,cutWords_nested] using
    h M R hM hR η hη hη' (fun m => r+k m) ((TowerBound.const r).add hk)

end SarnakK.PrimeTransfer
