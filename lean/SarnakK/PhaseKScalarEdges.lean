module

public import SarnakK.PlaneKOutcome
public import SarnakK.PhaseKScalarLift

/-!
# A logarithmic jet estimate from individual edge comparisons

The exponent for the top derivative can be chosen before the selected
graph and all its polynomial data. The only restrictions on the graph
are those supplied by the rich graph construction and the lifting theorem.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open SimLift MarkGraph Flatten Filter

open Overlap

set_option maxHeartbeats 1200000 in
theorem jets_from_edges (e : Coordinates K) (P : BallSupply K) {a b : ℕ}
    (ha : 0 < a) (hb : 1 < b) (B J₀ v : ℕ) (hv : 0 < v)
    {L R C : ℝ} (hL : 0 < L) (hR : 0 < R) (hc : 0 < C) (α A₀ : ℝ)
    (s p : ℕ) (g : LiftBudget) :
    ∃ t d u₀ : ℕ, 0 < t ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {i u H D : ℕ}, MarkedWindow a b B J₀ i u H X →
      i+1 ≤ D → D^t ≤ 2^i →
      let h := v*H
      let T := X/(h:ℝ)
      ∀ {Z : Finset (𝓞 K)} {E : Arcs Z (P.T (2^u))} {F : ↥Z → 𝓞 K → ℂ}
        {N : ℕ} {clear : ↥Z × ↥(P.T (2^u)) → Prop} {U : ↥Z → MvPolynomial J ℝ},
        Rich Z (P.T (2^u)) E F h (2^u) N L X R C ((2*D:ℝ)^5)⁻¹ →
        Selectable Z (P.T (2^u)) E F h (2^u) N L X R C ((2*D:ℝ)^5)⁻¹ clear →
        (∀ i, (U i).totalDegree ≤ s) →
        (∀ a ∈ E, rationalBelow a.1.2.val ≠ rationalBelow a.2.2.val →
          clear a.1 → clear a.2 → ∃ q, ScalarEdge e U (h:ℝ) s D p q a) →
        LiftsOn e E X h D B (scalarRequest s p) g →
        ScalarJets e E U X T (α*T^dK) A₀ D t d u₀ := by
  obtain ⟨t,d,u₀,ht,hjet⟩ := scalar_jets e P ha hb B J₀ v hv hL hR α A₀ s
    (terminalPower K g.modulus B s) g.loss p
  have h₀ := eventually_indices ha hb B J₀ (eventually_ge_atTop 0) (eventually_ge_atTop 0)
    (tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually (eventually_ge_atTop (512*C)))
  refine ⟨t,d,u₀,ht,?_⟩
  filter_upwards [hjet,h₀] with X hj hx
  intro i u H D w hi hpow h T Z E F N clear U hr hs hu he hl
  have hH' : (0:ℝ) < H := lt_of_lt_of_le (by positivity) w.side_lower
  have hH : 0 < H := by exact_mod_cast hH'
  obtain ⟨G,hG,A,W,z,S,q,hh,hd,hq,hq',hz,ho⟩ :=
    scalar_lift (Nat.mul_pos hv hH) (by omega) hc (hx w D hi).2.2 hr hs hu he hl
  exact hj w hi hpow hr hG hh hd hq hq' hz le_rfl ho

end SarnakK.PrimeTransfer.ArchPeriod
