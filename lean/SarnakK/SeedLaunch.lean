module

public import SarnakK.SeedRun
public import SarnakK.SeedInitialDictionary
public import SarnakK.LawEntropyPrice

/-!
# Compatible starting parameters for the seed, the grid and the prefix
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

open OrdinaryLaw Hecke OrdinaryLaw.EntropyGrid OrdinaryLaw.EntropyScale

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {T : ℕ → ℝ} {U : Ultrafilter ℕ} {Z ε : ℝ} {A : BallSupply K}

theorem start_parameters (P : Source A) (C : ℕ) (G₀ : RowGeometry e)
    (hT : Tendsto T (U : Filter ℕ) atTop) (hZ : 1 ≤ Z) (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : Mesh K C (meshSize (Module.finrank ℚ K) G₀.C n),
      ∃ (B : Chain P G n) (s : Start e T U n Z ε),
        B.first = initial n ∧ B.Cheap ∧ (n:ℝ) ≤ s.g ∧
        α*(n:ℝ)^2 ≤ s.g ∧ s.g ≤ (((2^n:ℕ):ℝ)^2) ∧
        1 ≤ s.cut.ceiling ∧ s.cut.ceiling ≤ allowance (2^n) ∧
        1 + Real.log (2 * (Ideal.absNorm (s.P.D.period s.η) : ℝ)) ≤
          (normCap K s.P.D.m:ℝ)^3 := by
  obtain ⟨α,hα,hs⟩ := initial_dictionary A e hT hZ hε
  have hc : 0 ≤ G₀.C := le_trans (by norm_num) G₀.large
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨α,hα,?_⟩
  filter_upwards [hs,ht.eventually (slope_large hα),launch P C hc,cheap P C hc,
    start_period_eventually e T U Z ε] with n hx hn hl hb hp
  intro G
  obtain ⟨s,hg⟩ := hx
  obtain ⟨B,hB⟩ := hl G
  exact ⟨B,s,hB,hb B hB,hn.trans hg,hg,by rw [← s.P.order]; exact s.upper,
    s.rate.one,by rw [← s.P.order]; exact s.cap,hp s⟩

end SarnakK.Seed
