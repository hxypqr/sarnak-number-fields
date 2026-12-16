module

public import SarnakK.LawEntropyPrefix
public import SarnakK.LawEntropyRecords
public import SarnakK.PrefixBridgeBuild

/-!
# Producing a recovery stage from fitted entropy records

The geometric data and the public frame are independent of all word
choices. In particular the budget is a bound on the entropy state and
the suffix residue cost, not on any externally supplied codebook.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw Hecke PrimeTransfer Frequency Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {P : BallSupply K} (L : UpperBox e Ω R U P)
    {A : EntropyState e R U} {H : EntropyHistory e R U}
    {B : Type} [Fintype B] {m : B → Ideal (𝓞 K)}
local notation "dK" => Module.finrank ℚ K

structure EntropyChart (L : UpperBox e Ω R U P) (G : EntropyState e R U) (N k n : ℕ) where
  measured : G.law = (L.law (3*N*k) : Measure (TimedOrbit K))
  index : ↥(cube e (2^n)) ≃ G.V
  site : ∀ x, G.site (index x) = x.val

structure EntropyGeometry (L : UpperBox e Ω R U P) (X : EntropySlots K)
    (F : PrefixFrame X.ideals m) (N : ℕ) (k n : X.Tuple → ℕ) (M c D H₀ W ξ : ℝ) : Prop where
  positive : 0 < N
  size : (2 : ℝ)^dK < 3/4 * (N : ℝ)^dK
  top : ∀ p ∈ P.T N, ∀ x : Fin dK → ℝ, ‖timeMul e p x‖ ≤ 3 * (N : ℝ) * ‖x‖
  start : ∀ p ∈ P.T N, IsCoprime F.c (Ideal.span {p})
  cells : ∀ p ∈ P.T N, IsCoprime X.period (Ideal.span {p})
  ideals : PrefixIdealBound K c
  c_one : 1 ≤ c
  d_one : 1 ≤ D
  h_one : 1 ≤ H₀
  w_one : 1 ≤ W
  target : 0 ≤ ξ
  distinct : Function.Injective m
  norm : ∀ u, (Ideal.absNorm (Ideal.span {F.d u}) : ℝ) ≤ D*H₀
  k_pos : ∀ j, 0 < k j
  bound : ∀ u, 3 * ‖timeMul e (F.d u)‖ ≤ k (prefixTuple u)
  scale : ∀ j, (k j : ℝ)^dK ≤ D * F.scale j
  padding : 0 ≤ M
  boxes : ((tiles e (M+1)).card : ℝ) ≤ D
  length : ∀ j, (k j : ℝ)*N ≤ M * ((2^(n j) : ℕ) : ℝ)
  side : ∀ j, ((2^(n j) : ℕ) : ℝ)^dK ≤ D*((N : ℝ)^dK*H₀)
  law : ∀ s j, F.p s j = slotWeights (X.I s) (X.x s) j
  variance : F.variance ≤ ξ
  missing : F.missing ≤ ξ

variable (C : EntropyLayout (EntropyHistory.start A) H) (F : PrefixFrame C.slots.ideals m)
    (hc : C.Resolves) (hq : F.c ≤ A.q)
    (hw : ∀ x, F.W (Ideal.Quotient.mk F.c x) = A.value x)
    {η : ℝ} (lo : ∀ i, EntropySlice (H.state i) η)

set_option maxHeartbeats 5000000 in
theorem EntropyLayout.build_stage (hR : Tendsto R (U : Filter ℕ) atTop)
    {N : ℕ} {k n : C.slots.Tuple → ℕ} {M c D H₀ W ξ : ℝ}
    (S : EntropyGeometry L C.slots F N k n M c D H₀ W ξ)
    (G : C.slots.Tuple → EntropyState e R U) (Y : ∀ j, EntropyChart L (G j) N (k j) (n j))
    {T : Finset (𝓞 K)} [Nonempty ↥T] [∀ i, Fintype (𝓞 K ⧸ principalRow T i)]
    {hn : ∀ i, principalRow T i ≠ ⊥} (hT : T = P.T N) {δ : ℝ} (hd : 0 ≤ δ)
    (Z : ∀ j, EntropyRecord (lo (C.baseIndex j)).state (G j)
      (C.alignedPublic F hc hq hw lo j (n j)) T hn δ)
    {r : ℝ} (hcost : ∀ j, Real.log (2 * (Fintype.card (Z j).Code : ℝ)) ≤ (G j).budget + r)
    (hbudget : ∀ j, Real.log (Ideal.absNorm F.c) + ((G j).budget + r) ≤
      D * prefixRoom H₀ ((N : ℝ)^dK) W)
    (hrow : ∑ j, C.slots.prob j * (δ + (Z j).ε) ≤ ξ) :
    ∃ Z : PrefixStage L N, Z.Control c D H₀ W ξ := by
  let _ : Nonempty ↥(P.T N) := hT ▸ (inferInstance : Nonempty ↥T)
  have hh (j : C.slots.Tuple) : Real.log (Ideal.absNorm F.c) +
      Real.log (Fintype.card (Z j).Code) ≤ D * prefixRoom H₀ ((N : ℝ)^dK) W := by
    have hle : (Fintype.card (Z j).Code : ℝ) ≤ 2 * Fintype.card (Z j).Code :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)
    exact (add_le_add le_rfl ((Real.log_le_log (by positivity) hle).trans
      (hcost j))).trans (hbudget j)
  have hprob (j : C.slots.Tuple) : ∏ s, F.p s (j s) = C.slots.prob j :=
    Finset.prod_congr rfl fun s _ => S.law s _
  refine F.build_stage hR S.positive S.size S.top S.start S.cells S.ideals S.c_one S.d_one
    S.h_one S.w_one S.target S.distinct S.norm k n S.k_pos S.bound S.scale S.padding S.boxes
    S.length S.side (fun j => (Z j).Code) hh (fun _ => δ) (fun j => (Z j).ε)
    (fun j => add_nonneg hd (Z j).nonneg) ?_ S.variance S.missing ?_
  · simpa only [hprob] using hrow
  exact fun j => Classical.choice (C.top_data F hc hq hw lo L j N (k j) (n j)
    (Z j) hT (Y j).measured (Y j).index (Y j).site)

end SarnakK.OrdinaryLaw
