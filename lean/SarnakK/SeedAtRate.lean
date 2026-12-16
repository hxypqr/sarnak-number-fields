module

public import SarnakK.SeedReady
public import SarnakK.SeedSitePacking

/-!
# A single finite entropy word with its rate and approximation error
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

open OrdinaryLaw PrimeTransfer Metric MeasureTheory
open scoped BigOperators
variable {K : Type} [Field K] [NumberField K] {a : 𝓞 K}
    {e : Coordinates K} {T : ℕ → ℝ} {U : Ultrafilter ℕ}
    {W : EntropyWindow e T U} {n ℓ R p : ℕ} {α γ C D F Z : ℝ}
    {J : Finset K} {Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {ν : Measure (TimedOrbit K)} [IsFiniteMeasure ν]

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem Prepared.word_at_rate (P : Prepared a n α γ) (hg : 0 < γ) (hD : 0 < D)
    (h : Ready a p J.card R α γ D F n ℓ) (hj : 10*J.card+2 ≤ R)
    (η : ProductIndex K → (𝓞 K)ˣ)
    (hs : InitialShape W P.D.m Z)
    (hT : Tendsto T (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ T (U : Filter ℕ) ν) (hΨ : Bornology.IsBounded Ψ)
    (hw : ∀ d ∈ P.D.family η, (timeMul e d) ⁻¹' W.region ⊆ Ψ)
    (u : ↥J → 𝓞 K) (hu : ∀ j : ↥J, (u j : K) = (a : K)*j.val)
    (hv : ∀ i, ∀ d ∈ P.D.family η, ∀ j : ↥J, ∃ k : ↥(querySites e P.D.m),
      k.val = W.site i + P.D.weak η d * u j)
    {g : SeedCode K p × (↥J → ℝ) → ℝ} (hm : Measurable g) (hb : ∀ z, |g z| ≤ 1)
    (hJ : ∀ j ∈ J, j ≠ 0) {δ : ℝ}
    (hδ : (∫ z, (fitWord (seedFunction g) z - prediction ν 0 z)^2 ∂ν) ≤ δ)
    (h₁ : rowPacking W.site (D*(normScale K P.D.m:ℝ)^2))
    (h₂ : rowPacking (fun k : ↥(querySites e P.D.m) => k.val) (D*(normScale K P.D.m:ℝ)^2)) :
    let A := P.cut hg h.choice
    ∃ c : ℝ, ((A.seed η).state W c).Rate A.ceiling (seedRate P.D.m ℓ) ∧
      ∃ w : EntropyWord ((A.seed η).state W c), w.error ≤
        2 * (((normCap K P.D.m:ℝ) / W.law.real Set.univ) * δ + J.card * A.lowerError) +
          4 * (P.D.m:ℝ)⁻¹ := by
  let A := P.cut hg h.choice
  let L := rowsCost K P.D.m D (Ideal.absNorm (Ideal.span {a}):ℝ)
  have hL : 0 < L := by
    have hn := normCap_pos K P.D.m
    unfold L rowsCost
    positivity
  let S := sampleSize A ℓ L
  have hS : 0 < S := mul_pos (div_pos (mul_pos hL A.μpos) A.pos) (P.sample_pos ℓ)
  have hq := queryBits_le e (show 4 ≤ P.D.m from le_trans (by decide) (P.eight h.choice))
    (P.to_order h.queries) (P.to_order h.logs)
  let c := wordBudget K P.D.m S (queryBits e P.D.m)
  refine ⟨c,P.rate hg h.choice h.sizes (P.to_order h.cap) η W hs.site_count hL.le
    (rowsCost_size hs.site_count (P.to_order h.samples)) (queryBits_nonneg e _) hq,?_⟩
  have hl := P.message_bound hg h.choice h.sizes (P.to_order h.norm) (P.to_order h.logs)
    η (P.to_order h.payload)
  exact A.seed_word η W hT hν hΨ hw (fun k : ↥(querySites e P.D.m) => k.val)
    u (by rw [P.denom]; exact hu) hv hm hb hJ hδ (fun d hd => (P.family_range η d hd).2)
    h₁ h₂ (P.sample_pos ℓ) (P.sample_le ℓ) hS (inv_pos.mpr (zero_lt_one.trans_le P.one))
    (by rw [P.denom]; exact le_rfl)
    (P.small_variance hg h.choice hD hj hs.site_count (P.to_order h.variance))
    (Nat.le_ceil (2*S)) (add_le_add hl le_rfl)

end SarnakK.Seed
