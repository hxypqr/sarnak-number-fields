module

public import SarnakK.SeedCut
public import SarnakK.SeedCost
public import SarnakK.LawEntropyState

/-!
# Initial periodic state for the entropy iteration

The state carries the exact cut weight, its cap and the original
reciprocal mass. The initial selector is produced by sampling a sparse
mask. The integral estimate is on the same normalized law used by
subsequent entropy steps.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open NumberField Filter MeasureTheory Seed Sampling
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K} {R : ℕ → ℝ}
    {U : Ultrafilter ℕ}
local notation "Y" => TimedOrbit K

structure SeedFamily (K : Type) [Field K] [NumberField K] where
  q : Ideal (𝓞 K)
  ne : q ≠ ⊥
  P : Finset (𝓞 K)
  resolves : ∀ i ∈ P, q ≤ Ideal.span {i}
  nonzero : ∀ i ∈ P, i ≠ 0
  mass : ℝ
  mass_eq : ∑ i ∈ P, invNorm i = mass
  pos : 0 < mass
  low : ℝ
  high : ℝ
  low_pos : 0 < low
  ordered : low ≤ high

def SeedFamily.state (A : SeedFamily K) (W : EntropyWindow e R U) (c : ℝ) :
    EntropyState e R U where
  toEntropyWindow := W
  q := A.q
  ne := A.ne
  W := firstWeight A.q A.P id A.mass A.low A.high
  cap := A.mass⁻¹ * A.high
  budget := c
  nonneg z := (firstWeight_bounds (B := A.P) (d := id) (U := A.low) A.pos (A.low_pos.le.trans A.ordered) z).1
  bound z := (firstWeight_bounds (B := A.P) (d := id) (U := A.low) A.pos (A.low_pos.le.trans A.ordered) z).2
  mean := by
    let _ := quotientAlphabet A.ne
    exact weight_integral_le_one (d := id) A.resolves A.nonzero A.mass_eq A.pos A.low A.high A.ordered
  invariant := fun t ht z => firstWeight_unit t ht z

variable {T : Type} [Fintype T] [Nonempty T] [MeasurableSpace T] [MeasurableSingletonClass T]
    {J V : Finset K}

set_option maxHeartbeats 1800000 in
theorem SeedFamily.word (A : SeedFamily K) (W : EntropyWindow e R U) (c : ℝ)
    (r : T → Record J V) (hJ : ∀ s ∈ J, s ≠ 0)
    {θ S E : ℝ} (hθ : 0 < θ) (h1 : θ ≤ 1) (hs : 0 < S) (he : 0 < E)
    (hw : ∀ t, ∀ i ∈ (r t).active, A.low ≤ (r t).w i)
    (hsize : ∀ t, (r t).eligible.card * θ ≤ S)
    (hE : ∀ t, (∑ i ∈ (r t).active, (r t).ρ i) * ((J.card : ℝ)^2 / (A.low * θ^J.card)) ≤ E)
    {m : ℕ} (hm : 2 * S ≤ m)
    (hc : Real.log (2 * (Fintype.card T : ℝ)) + m * Real.log ((V.card : ℝ) * 2 + 1) ≤ c)
    (t : Y → T) (ht : Measurable t)
    (hrows : ∀ᵐ y ∂W.law, (r (t y)).matches (fun i => (W.site i : K))
      (fun i => firstWeight A.q A.P id A.mass A.low A.high
        (readIdeal e A.q A.ne y.2 + Ideal.Quotient.mk A.q (W.site i))))
    {δ : ℝ} (hδ : (∫ y, (r (t y)).loss (seedBit y) (fun i => prediction W.law i y)
      ∂unitMass W.law) ≤ δ) :
    ∃ g : EntropyWord (A.state W c), g.error ≤ 2 * δ + 4 * E := by
  exact (A.state W c).initial hc (seed_dictionary (e := e) W.positive r hJ hθ h1 A.low_pos
    hs he hw hsize hE hm t ht W.site W.injective A.ne
    (firstWeight A.q A.P id A.mass A.low A.high) hrows hδ)

end SarnakK.OrdinaryLaw
