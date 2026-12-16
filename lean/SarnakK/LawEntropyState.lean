module

public import SarnakK.LawEntropyPeriod
public import SarnakK.LawEntropyReindex

/-!
# Data carried between successive entropy steps

A state fixes the sampled window, sites, periodic weight and logarithmic
budget. A word in this state carries its finite dictionary and selector.
In particular the selector can be fixed before any subsequent cells are
chosen. The initial dictionary uses the same mean-square normalization.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K

abbrev quotientAlphabet {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) : Fintype (𝓞 K ⧸ q) := by
  let _ : Finite (𝓞 K ⧸ q) := (Ideal.absNorm_ne_zero_iff q).mp
    (Ideal.absNorm_eq_zero_iff.not.mpr hq)
  exact Fintype.ofFinite _

structure EntropyWindow (e : Coordinates K) (R : ℕ → ℝ) (U : Ultrafilter ℕ) where
  V : Type
  finiteSites : Fintype V
  hasSite : Nonempty V
  site : V → 𝓞 K
  injective : Function.Injective site
  region : Set (Fin (Module.finrank ℚ K) → ℝ)
  bounded : Bornology.IsBounded region
  boundary : volume (frontier region) = 0
  law : Measure Y
  finiteLaw : IsFiniteMeasure law
  positive : 0 < law.real Set.univ
  sampled : TimedSamples e region R (U : Filter ℕ) law

attribute [instance] EntropyWindow.finiteSites EntropyWindow.hasSite EntropyWindow.finiteLaw

structure EntropyState (e : Coordinates K) (R : ℕ → ℝ) (U : Ultrafilter ℕ)
    extends EntropyWindow e R U where
  q : Ideal (𝓞 K)
  ne : q ≠ ⊥
  W : (𝓞 K ⧸ q) → ℝ
  cap : ℝ
  budget : ℝ
  nonneg : ∀ b, 0 ≤ W b
  bound : ∀ b, W b ≤ cap
  mean : let _ := quotientAlphabet ne; (𝔼 b, W b) ≤ 1
  invariant : ∀ t, IsUnit t → ∀ b, W (t * b) = W b

variable {e : Coordinates K} {R : ℕ → ℝ} {U : Ultrafilter ℕ}

theorem EntropyState.cap_nonneg (A : EntropyState e R U) : 0 ≤ A.cap :=
  (A.nonneg 0).trans (A.bound 0)

structure EntropyWord (A : EntropyState e R U) where
  words : Finset (A.V → ℝ)
  nonempty : words.Nonempty
  cost : Real.log (2 * (words.card : ℝ)) ≤ A.budget
  bound : ∀ w ∈ words, ∀ x, |w x| ≤ 1
  pick : Y → A.V → ℝ
  measurable : Measurable pick
  mem : ∀ y, pick y ∈ words

variable {A : EntropyState e R U}

def EntropyWord.error (w : EntropyWord A) : ℝ :=
  wordError e A.law A.q A.ne A.W A.site w.pick

theorem EntropyWord.error_nonneg (w : EntropyWord A) : 0 ≤ w.error :=
  integral_nonneg fun _ => Finset.expect_nonneg fun _ _ => mul_nonneg (A.nonneg _) (sq_nonneg _)

/-- Accepts the dictionary, cost and integral supplied by the seed step. -/
theorem EntropyState.initial (A : EntropyState e R U) {c E : ℝ} (hc : c ≤ A.budget)
    (h : ∃ D : Finset (A.V → ℝ), D.Nonempty ∧ Real.log (2 * (D.card : ℝ)) ≤ c ∧
      (∀ w ∈ D, ∀ i, |w i| ≤ 1) ∧ ∃ g : Y → A.V → ℝ, Measurable g ∧ (∀ y, g y ∈ D) ∧
        (∫ y, 𝔼 i, A.W (readIdeal e A.q A.ne y.2 + Ideal.Quotient.mk A.q (A.site i)) *
          (prediction A.law (A.site i : K) y - g y i)^2 ∂unitMass A.law) ≤ E) :
    ∃ w : EntropyWord A, w.error ≤ E := by
  obtain ⟨D,hD,hcost,hbound,g,hg,hmem,he⟩ := h
  exact ⟨⟨D,hD,hcost.trans hc,hbound,g,hg,hmem⟩,he⟩

/-- The geometric statements used by one tuple of cells. -/
structure RowExtension (A : EntropyState e R U)
    {S : Type} [Fintype S] {I : S → Type} (p : (Σ s, I s) → Ideal (𝓞 K)) (η : ℝ) where
  target : EntropyWindow e R U
  multiplier : (∀ s, I s) → 𝓞 K
  rows : ∀ d, RowCover (rowModulus p d) (multiplier d) target.site A.site
  inside : ∀ d, (timeMul e (multiplier d)) ⁻¹' target.region ⊆ A.region
  separate : ∀ (d : ∀ s, I s) (t : S) (i : I t), d t ≠ i → ∀ x y,
    Ideal.absNorm (Ideal.span {target.site x - target.site y}) <
      (∏ s, Ideal.absNorm (p ⟨s,d s⟩)) * Ideal.absNorm (p ⟨t,i⟩)
  size : ∀ d, (target.law.real Set.univ)⁻¹ *
    ((Ideal.absNorm (rowModulus p d) : ℝ)^2 * Fintype.card A.V / Fintype.card target.V) ≤
      η * (A.law.real Set.univ)⁻¹

end SarnakK.OrdinaryLaw
