module

public import SarnakK.AnalyticKGlobal
public import SarnakK.AnalyticKConductor

/-!
# Conductor estimates from the completed functions alone

The absolute majorant comes from ideal counting. No nonvanishing
hypothesis is needed to bound a given regularization.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem CompletedHecke.unconditional_conductor (h : CompletedHecke K) :
    ConductorEstimate K := by
  obtain ⟨A,hA,ha⟩ := unconditional_right_bound K
  have ha' := zero_lt_one.trans_le hA
  refine ⟨2*A*(discrBase K)^2*12^(2*Module.finrank ℚ K+2),by positivity,4,?_⟩
  intro b hb φ hφ M hm hM χ hr D z hz
  exact h.uniform hA ha hb hφ hm hM hr D hz

theorem CompletedHecke.unconditional_growth (h : CompletedHecke K) :
    NormAlternative K ∧ BroadGrowth K :=
  ⟨h.unconditional_equation.alternative,h.unconditional_conductor.broad⟩

end SarnakK.Hecke
