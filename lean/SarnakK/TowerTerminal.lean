module

public import SarnakK.TowerWitness
public import SarnakK.RaisingBridgeSmoothRate

/-!
# The matched terminal estimate from directional approximation and top atoms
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


open Amplification

set_option maxHeartbeats 1600000 in
theorem CutModel.matched_terminal_of_top (model : CutModel e S)
    (apx : TowerCellCutApproximation A e S) (top : TowerTopCells A e S) :
    A.MatchedTerminal e S := by
  intro L hL D hD
  obtain ⟨B,J,hB,hJ,hupper⟩ := top L hL D hD
  refine ⟨B,J,hB,hJ,?_⟩
  intro M R hM hR η hη hη' k hk
  have hp : 0 < 2*(M+1) := by positivity
  obtain ⟨d,hd⟩ := controlled_parameters hJ hp hR hη hη'
  obtain ⟨ξ,G,C,hξ,hξ',hC,hG,hw⟩ := model.tower_witness_rate apx hL hJ hp hR hd hk
  refine ⟨d,ξ,hξ,hξ',?_⟩
  intro c hc hc'
  obtain ⟨U,hU,hu⟩ := hw c hc hc'
  have he (m) := (explicit_cutoffs (d m) hp hR C (hG m)).1
  have he' := hd.atom hR (.const C) (fun _ => hC)
  obtain ⟨T,hT,ht⟩ := hupper _ (hd.cuts K hk) ξ c _ hξ hc he hc' he'
  refine ⟨fun _ => C,G,fun _ => hC,hG,_,hT.maximum hU,?_⟩
  intro m t hmt h hdy h₁ h₂ h₃ h₄ Y hY F hF i hi P hcell
  have hs := terminal_scale hdy h₁ h₂ h₃ h₄ hY.lower hi
  have hi' : U m ≤ i := ((le_max_right _ _).trans hmt).trans (Finset.mem_Ico.mp hi).1
  have htop := ht m t ((le_max_left _ _).trans hmt) h hdy h₁ h₂ h₃ h₄ Y hY i hi P hcell
  obtain ⟨hcard,hW⟩ := hu m i hi' hs hcell
    (Finset.Ico (B*t) (D*(B*t))) (fun u => A.T (2^u)) htop
  exact ⟨hcard,hW F hF⟩

theorem CutModel.matched_terminal_of_smooth (model : CutModel e S) (ha : ThinBall A)
    (apx : TowerCellCutApproximation A e S) (hs : TowerSmoothMarkedDecay A e S) :
    A.MatchedTerminal e S :=
  model.matched_terminal_of_top apx (model.tower_top_of_smooth ha hs)

end SarnakK.PrimeTransfer
