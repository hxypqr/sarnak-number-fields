module

public import SarnakK.PrefixBridgeRound
public import SarnakK.PrefixBridgeSample
public import SarnakK.RowBridgePrimeCost

/-!
# Simultaneous choice of top radii and atom bounds

The choice is independent of all the prefix cells and words.
The atom constant depends on the supply and the field, and the
same constant works for every lower bound on the new radii.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField Filter CellLaw Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

abbrev EntropySlots.prefixN (S : EntropySlots K) (b : S.Tuple) :=
  prefixRadius dK (S.spanSize b)

set_option maxHeartbeats 1800000 in
theorem RowAnalysis.prefix_atom (A : RowAnalysis e) (P : BallSupply K) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ M : ℕ, ∃ a : ℝ, 1 ≤ a ∧ ∀ (S : EntropySlots K) (s : S.S),
      (∀ l, (S.ideals l).IsPrime) →
      Pairwise (fun i j => IsCoprime (S.ideals i) (S.ideals j)) →
      (∀ b, a ≤ S.spanSize b) →
      (∀ b, S.spanSize b ≤ (S.x s (b s))^2) →
      ∃ hne : ∀ b, Nonempty ↥(P.T (S.prefixN b)),
        (∀ b, 0 < S.prefixN b) ∧ (∀ b, M ≤ S.prefixN b) ∧
        (∀ b, (S.prefixN b : ℝ)^dK ≤ S.spanSize b ∧
          S.spanSize b ≤ 4/3 * (S.prefixN b : ℝ)^dK) ∧
        ∀ i : ↥(prefixBands P S.prefixN hne).pool,
          bandAtom S.prob (prefixBands P S.prefixN hne).label i * Ideal.absNorm i.val ≤ κ / S.v s := by
  obtain ⟨c,hc,h₁⟩ := A.prime_cost P (D := 2) le_rfl
  obtain ⟨t,ht⟩ := eventually_atTop.mp h₁
  obtain ⟨q,hq⟩ := P.nonempty_tail
  refine ⟨max 1 (8 * (2*c) * (dK : ℝ) * Real.log 4),le_max_left _ _,fun M => ?_⟩
  obtain ⟨a,ha,hr⟩ := prefix_radius_ge (show 0 < dK from Module.finrank_pos)
    (max (max 1 M) (max t q))
  refine ⟨a,ha,fun S s hp hpair hl hu => ?_⟩
  have hN (b) : max (max 1 M) (max t q) ≤ S.prefixN b := (hr _ (hl b)).1
  have hpos (b) : 0 < S.prefixN b :=
    (le_max_left 1 M).trans ((le_max_left _ _).trans (hN b))
  have hM (b) : M ≤ S.prefixN b :=
    (le_max_right 1 M).trans ((le_max_left _ _).trans (hN b))
  have hne (b) := hq _ ((le_max_right t q).trans ((le_max_right _ _).trans (hN b)))
  refine ⟨hne,hpos,hM,fun b => (hr _ (hl b)).2,fun i => ?_⟩
  have hcount (b) := (ht _ ((le_max_left t q).trans ((le_max_right _ _).trans (hN b)))
    (c * Real.log (S.prefixN b)) le_rfl).1
  exact (prefixBands_atom P S S.prefixN hne s hp hpair hpos
    (fun b => (hr _ (hl b)).2.1) (fun b => (hr _ (hl b)).2.2) hu
    (zero_le_one.trans hc) hcount i).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (S.mass_pos s).le)

end SarnakK.OrdinaryLaw
