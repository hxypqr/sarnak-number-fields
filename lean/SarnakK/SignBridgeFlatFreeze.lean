module

public import SarnakK.SignBridgeFlatSlope
public import SarnakK.SignBridgeFlatThresholds

/-!
# Common values across every ordered derivative of the current level
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped BigOperators ComplexConjugate Classical

open Frequency RobustSet Overlap MeasureTheory

variable {Ω V J I ι : Type} [MeasurableSpace Ω] [Fintype I] [Fintype ι]
    {A : Finset V} {μ : Measure Ω}
    {G H : Finset ((↥A × J) × (↥A × J))} {Y N C W e K ρ L : ℝ}

variable {κ : Type} [Fintype κ] {M S η : ℝ} {d n : ℕ}
    {P : ↥A → Jet ι κ} {Δ : ((↥A × J) × (↥A × J)) → ι → ℝ}

theorem freeze {m : ℝ} (hY : 0 < Y) (D : EdgeData μ I G Y N C W e) (hs : H ⊆ G)
    (hc : 0 < C) (hL : 0 < L) (hA : (A.card:ℝ) ≤ L*Y)
    (hr : 0 < ρ) (hh : ρ*Y*N^2 ≤ (H.card:ℝ)) (hN : 0 < N)
    (hb : overlap (Entries κ ι d) ≤ m)
    (he : (1/Y)*(2*e^2)*W ≤ ρ/(4*m*L))
    (hk : 1 ≤ K) (hm : 0 ≤ M) (hp : ∀ x, Along (P x) d)
    (ht : Matches H Δ P d K)
    (hv : Ends H fun x => Level (P x) (d+1) K M) :
    ∃ E ⊆ H, retain C L m ρ*Y*N^2 ≤ (E.card:ℝ) ∧
      ∃ a : Entries κ ι d → ℝ, Ends E fun x => Near (P x) d K (3*width ι K M) a := by
  have hK := zero_lt_one.trans_le hk
  have hw := hK.trans_le (width_le ι hK.le hm)
  have hu : 0 < overlap (Entries κ ι d) := by unfold overlap; positivity
  have hx : (1/Y)*(2*e^2)*W ≤ ρ/(4*overlap (Entries κ ι d)*L) := by
    refine he.trans (div_le_div_of_nonneg_left hr.le (by positivity) ?_)
    gcongr
  have hd (g) (hg : g ∈ H) : ‖values (P g.1.1) d - values (P g.2.1) d‖ ≤ width ι K M := by
    exact (hp _).close le_rfl hK.le hm (hv g hg).2 (-Δ g)
      (by rw [norm_neg]; exact (ht g hg).1) (fun z => (ht g hg).2 z _ le_rfl)
  obtain ⟨a,E,hE,hsize,ha⟩ := choose hY D hs (fun x => values (P x) d) hw hd
    hc hL hA hr hh hN hx
  refine ⟨E,hE,le_trans ?_ hsize,a,?_⟩
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_trans (min_le_right _ _) ?_) hY.le) (sq_nonneg N)
    refine div_le_div_of_nonneg_left (sq_nonneg ρ) (by positivity) ?_
    gcongr
  intro g hg
  exact ⟨(hp _).near le_rfl hK.le (hv g (hE hg)).1 (ha g hg).1,
    (hp _).near le_rfl hK.le (hv g (hE hg)).2 (ha g hg).2⟩

end SarnakK.Flatten
