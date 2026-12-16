module

public import SarnakK.RealizeKPairRestore

/-!
# Uniform graph-subgroup extraction for two dilated vertical tests
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev Lifting OrdinaryLaw Filter MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {p : Presentation} {M : Realization p} {r s D b v : ℕ}
local notation "dK" => Module.finrank ℚ K

def EdgeEstimate (e : Coordinates K) (r s v : ℕ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∀ᶠ D : ℕ in atTop, ∀ L : ℕ, D^b ≤ L →
    ∀ {p : Presentation} {M : Realization p}, NilSize M s D → p.dim = r →
    ∀ {F H : Space p.dim → ℂ}, p.chart.Observable p.L F → p.chart.Observable p.L H →
    ∀ (j : Fin p.dim), (∀ i, i ≤ j) → ∀ {m : ℤ}, Character M j m F → m ≠ 0 → m.natAbs ≤ D →
    ∀ g : 𝓞 K → M.G × M.G, g ∈ (square e M s).paths →
      ((D^v:ℕ):ℝ)⁻¹ ≤ ‖cubeMean e L (raw M F H) g‖ →
      Relation e M j s L (D^b) g

theorem PairEstimate.restore (h : PairEstimate e r s v) : EdgeEstimate e r s v := by
  obtain ⟨b,hb,h⟩ := h
  have he : b ≤ restoredPower r s b := (Nat.le_add_left _ _).trans (le_max_left _ _)
  refine ⟨_,hb.trans_le he,?_⟩
  filter_upwards [eventually_ge_atTop 11,eventually_ge_atTop (s+1),
    eventually_ge_atTop ((s+1)^(r+r)),eventually_ge_atTop (s*s).factorial] with D hd hs hr hf
  intro L hL p M hM hp F H hF hH j hj m hm hm' hm'' g hg hmean
  have hl := (Nat.pow_le_pow_right (by omega : 0 < D) he).trans hL
  have hn := h D L hd hs hr hl hM hp.le hF hH j hj hm hm' hm'' g hg hmean
  rw [← hp] at hr ⊢
  exact normalized_restore hM (by omega) hs hr hf hl hj hn

theorem edge_estimate (hc : CentralEstimate e (s*s)) (r v : ℕ) : EdgeEstimate e r s v :=
  (pair_estimate hc r v).restore

def DilatedEstimate (e : Coordinates K) (r s v : ℕ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∀ᶠ D : ℕ in atTop, ∀ L : ℕ, D^b ≤ L →
    ∀ {p : Presentation} {M : Realization p}, NilSize M s D → p.dim = r →
    ∀ {F H : Space p.dim → ℂ}, p.chart.Observable p.L F → p.chart.Observable p.L H →
    ∀ (j : Fin p.dim), (∀ i, i ≤ j) → ∀ {m : ℤ}, Character M j m F → m ≠ 0 → m.natAbs ≤ D →
    ∀ g k : Fin p.dim → MvPolynomial (Fin dK) ℝ, (∀ i, (g i).totalDegree ≤ s) →
      (∀ i, (k i).totalDegree ≤ s) →
    ∀ x y a c : 𝓞 K,
      ((D^v:ℕ):ℝ)⁻¹ ≤ ‖𝔼 t : ↥(cube e L),
        F (coords g (rawTime e (site x a (firstPoint e + t.val)))) *
        conj (H (coords k (rawTime e (site y c (firstPoint e + t.val)))))‖ →
      Relation e M j s L (D^b) (dilated e M g k x y a c)

theorem EdgeEstimate.dilated (h : EdgeEstimate e r s v) : DilatedEstimate e r s v := by
  obtain ⟨b,hb,h⟩ := h
  refine ⟨b,hb,?_⟩
  filter_upwards [h] with D hD
  intro L hL p M hM hp F H hF hH j hj m hm hm' hm'' g k hg hk x y a c hu
  apply hD L hL hM hp hF hH j hj hm hm' hm'' _ (dilated_path hg hk x y a c)
  simp only [cubeMean,raw_dilated]
  exact hu

theorem dilated_estimate (hc : CentralEstimate e (s*s)) (r v : ℕ) : DilatedEstimate e r s v :=
  (edge_estimate hc r v).dilated

end SarnakK.PrimeTransfer.MarkWave.NilPair
