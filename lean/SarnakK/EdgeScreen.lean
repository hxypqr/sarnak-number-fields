module

public import SarnakK.EdgeWindowSum
public import SarnakK.EdgeResidue
public import SarnakK.CharBridgeAtoms

/-!
# Frequency cutoff for quotient twists including the exceptional residue classes
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open MeasureTheory NumberField NumberField.mixedEmbedding CompactFourier Frequency Hecke
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

local notation "V" => mixedEmbedding.mixedSpace K

variable (R : ArchPeriod K) [MeasurableSpace R.Torus] [BorelSpace R.Torus]
    (μ : Measure R.Torus) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

open ColourMatrix
variable {I : Type} [Fintype I] {Z P : Finset (𝓞 K)}
    {E : Finset ((↥Z × ↥P) × (↥Z × ↥P))}
    {r A Y N C W e : ℝ}

variable {U : BallSupply K} {Q b : ℕ}

omit [MeasurableSpace R.Torus] [BorelSpace R.Torus] in
theorem edge_trivial (hb : 0 < b) (η : MulChar (labelRing K b) ℂ)
    (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ) :
    ‖edgeCharacter U η Q σ t‖ ≤ ∑ p : ↥(U.T Q), |edgeAtom U Q p.val| := by
  have : Finite (labelRing K b)ˣ := residue_units_finite K hb
  let : Fintype (labelRing K b)ˣ := Fintype.ofFinite _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hη : ‖η (reduceLabel K b p.val)‖ ≤ 1 := by
    by_cases hu : IsUnit (reduceLabel K b p.val)
    · exact (Complex.norm_eq_one_of_mem_rootsOfUnity (η.apply_mem_rootsOfUnity hu.unit)).le
    · rw [η.map_nonunit hu,norm_zero]
      exact zero_le_one
  have hp : p.val ≠ 0 := fun he => (U.bounds _ _ p.property).1.ne_zero (by simp [he])
  rw [norm_mul,norm_mul,archPhase_unit σ t hp,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hη

omit [BorelSpace R.Torus] [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
theorem screened (s : R.Smear μ r A) (hb : 0 < b)
    (η : MulChar (labelRing K b) ℂ) (ξ : R.Torus →ₜ* Circle)
    {δ m ε : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/2) (hm : 0 ≤ m)
    (htail : 8*δ*A*(r⁻¹)^(dK+1) * (∑ p : ↥(U.T Q), |edgeAtom U Q p.val|) ≤ ε)
    (h : R.Quiet δ ξ → ∀ (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ),
      ξ.comp R.project = polarChar σ t →
      ‖edgeCharacter U η Q σ t‖ ≤ (if η = 1 then m else 0) + ε) :
    ‖∑ p : ↥(U.T Q), amp μ s.k (fun i : ↥(U.T Q) => R.point i.val)
        (fun i => edgeAtom U Q i.val) ξ p * η (reduceLabel K b p.val)‖ ≤
      (if η = 1 then m else 0) + ε := by
  obtain ⟨t,ht⟩ := polar_decomposition (ξ.comp R.project)
  rw [edgeCharacter_amp U R μ _ _ _ ht,norm_mul]
  by_cases hξ : R.Quiet δ ξ
  · exact (mul_le_of_le_one_left (norm_nonneg _) (coeff_unit μ s.one.mass ξ)).trans
      (h hξ _ _ ht)
  exact (mul_le_mul (s.tail _ hδ hd ξ hξ) (edge_trivial hb η _ _) (norm_nonneg _)
    ((norm_nonneg _).trans (s.tail _ hδ hd ξ hξ))).trans
      (htail.trans (le_add_of_nonneg_left (ite_nonneg hm le_rfl)))

end SarnakK.PrimeTransfer.ArchPeriod
