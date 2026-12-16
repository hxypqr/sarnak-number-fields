module

public import SarnakK.CentredVolume

/-!
# Quantitative two-form input on the actual centred cube domains
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

/-- The two volume errors at a finite scale. A singleton is tested
using the product of two independent copies, hence the squared error. -/
def KaiScale (e : Coordinates K) {m : ℕ} (i w : ℕ) (b : CubeSpace (𝓞 K) m) (R : ℝ) : Prop :=
  let V := volume.real (classBody e w b R)
  let N := (classScale R : ℝ)
  (∀ S : Finset (Finset (Fin m)), 2 ≤ S.card →
    2 ≤ dK * (m+1) →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      HasIndex K (classModulus w) (vertex (𝓞 K) u) (vertex (𝓞 K) v)) →
    |(latticeSum K (centredBox e R) w S b - V * ((dedekindZeta_residue K)⁻¹ ^ S.card *
        (∏' p, latticeFactor K w S b p))) / N ^ (dK * (m+1))| ≤ (i:ℝ)⁻¹) ∧
  (∀ v : Finset (Fin m), 2 ≤ (dK * (m+1)) * 2 → PairIndex K w v →
    |(pairSum K (centredBox e R) w v b - V ^ 2 * ((dedekindZeta_residue K)⁻¹ ^ 2 *
        (∏' p, pairFactor K w v b p))) / N ^ ((dK * (m+1)) * 2)| ≤ ((i:ℝ)⁻¹)^2)

/-- External linear-forms input, specialized to the fixed integral
basis and the cube systems (Kai, arXiv:2306.16983, Theorem 12.1
and Remark 12.2). The modulus is at most i, the radius is at least
2^i and the translated origins stay in the coordinate box. These
conditions allow an exponent greater than two in the logarithmic
saving to absorb the implied constants. -/
def QuantitativeKai (e : Coordinates K) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ᶠ i : ℕ in atTop, ∀ R : ℝ, 2^i ≤ R →
    ∀ w : ℕ, 2 ≤ w → classModulus w ≤ i →
    ∀ b : CubeSpace (𝓞 K) m, ‖realParameters e b‖ ≤ (⌊R⌋₊:ℝ) →
      KaiScale e i w b R

theorem QuantitativeKai.counts {e : Coordinates K} (h : QuantitativeKai e)
    (m : ℕ) (hm : 2 ≤ m) : CentredCounts e m := by
  intro w hw b
  have hb : ∀ᶠ R : ℝ in atTop, ‖realParameters e b‖ ≤ (⌊R⌋₊:ℝ) :=
    (tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop).eventually
      (eventually_ge_atTop _)
  have ht : Tendsto (fun i : ℕ => (i:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hi : ∀ᶠ i : ℕ in atTop, ∀ᶠ R : ℝ in atTop, KaiScale e i w b R := by
    filter_upwards [h m hm,eventually_ge_atTop (classModulus w)] with i h' hi
    filter_upwards [hb,eventually_ge_atTop (2^i : ℝ)] with R hb' hR
    exact h' R hR w hw hi b hb'
  constructor
  · intro S hs hd hidx
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨i,hi',he⟩ := (hi.and (ht.eventually (gt_mem_nhds hε))).exists
    filter_upwards [hi'] with R h'
    rw [Real.dist_eq,sub_zero]
    exact (h'.1 S hs hd hidx).trans_lt he
  intro v hd hidx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht' := ht.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at ht'
  obtain ⟨i,hi',he⟩ := (hi.and (ht'.eventually (gt_mem_nhds hε))).exists
  filter_upwards [hi'] with R h'
  rw [Real.dist_eq,sub_zero]
  exact (h'.2 v hd hidx).trans_lt he

end SarnakK.PrimeClasses
