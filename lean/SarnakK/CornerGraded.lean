module

public import SarnakK.CornerObserve
public import SarnakK.CornerClosure
public import SarnakK.CornerLocal
public import SarnakK.MarkWaveWeighted

/-!
# Uniform detection for a whole graded wave dictionary
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open Finset NumberField DifferenceLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open PrimeTransfer MarkWave Hecke PrimeClasses OrdinaryLaw

variable {T : Finset Letter}

theorem lattice_corners (e : Coordinates K) (hT : ∀ b ∈ T, LatticeLaw b.data.chart) :
    ∃ s : ℕ, 2 ≤ s ∧ ∀ n ≥ s, CornerFamily (latticeWaves e T) n := by
  obtain ⟨s,hs,h⟩ := corner_iUnion (T := T) (W := latticeSignals e)
    (fun b hb => Letter.corner (hT b hb) e)
  refine ⟨s,hs,fun n hn => ?_⟩
  exact ((h n hn).union ((corner_constant 1 (by simp) n).union
    (corner_constant 0 (by simp) n))).phase

theorem graded_corners (e : Coordinates K) (d : Grades)
    (hT : ∀ b ∈ T, LatticeLaw b.data.chart) :
    ∃ s : ℕ, 2 ≤ s ∧ ∀ n ≥ s, CornerFamily (weightedWaves e T d) n := by
  have hw : ∀ b ∈ T.image (enlarge d), LatticeLaw b.data.chart := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact hT a ha
  obtain ⟨s,hs,h⟩ := lattice_corners e hw
  exact ⟨s,hs,fun n hn => (h n hn).mono weighted_subset⟩

theorem graded_local (e : Coordinates K) (d : Grades)
    (hT : ∀ b ∈ T, LatticeLaw b.data.chart) :
    ∃ s : ℕ, 2 ≤ s ∧ ∀ A : BallSupply K, RangeLocal A e (weightedWaves e T d) s := by
  obtain ⟨s,hs,h⟩ := graded_corners e d hT
  exact ⟨s,hs,fun A => local_from_corners A e hs (h s le_rfl)⟩

end SarnakK.Malcev
