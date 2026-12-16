module

public import SarnakK.EdgeFromCover
public import SarnakK.ResidueTwists
public import SarnakK.CharBridgeSmear

/-!
# Pass from zero-extended prime characters to the quotient twist estimates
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

variable [MeasurableSpace (R.Torus →ₜ* Circle)]
  [DiscreteMeasurableSpace (R.Torus →ₜ* Circle)]

set_option maxHeartbeats 1200000 in
theorem edge_residue {b : ℕ} (hb : 0 < b)
    (D : FourierCover μ I E Y N C W e)
    (l : I → 𝓞 K) (hembed : ∀ p : ↥P, l (D.embed p) = p.val)
    (hprime : ∀ p, Prime (Ideal.span {l p}))
    (hinj : Function.Injective (fun p => Ideal.span ({l p} : Set (𝓞 K))))
    {L ε : ℝ} (hL : 0 ≤ L) (hbound : ∀ i, D.a i ≤ L)
    (hcost : ε + (b.primeFactors.card:ℝ)*dK*L ≤ e)
    (hchar : ∀ η : MulChar (labelRing K b) ℂ, ∀ ξ,
      ‖∑ i, D.data.χ ξ i * η (reduceLabel K b (l i))‖ ≤
        (if η = 1 then D.main ξ else 0) + ε) :
    ∀ H : Subgroup (labelRing K b)ˣ, ∃ g : I → (labelRing K b)ˣ ⧸ H,
      (∀ p : ↥P, g (D.data.embed p) = QuotientGroup.mk' H (labelUnit b p.val)) ∧
      ∀ a : ↥Z → (labelRing K b)ˣ ⧸ H, TwistInput D.data a g := by
  intro H
  have : Finite (labelRing K b)ˣ := residue_units_finite K hb
  let : Fintype ((labelRing K b)ˣ ⧸ H) := Fintype.ofFinite _
  let g (p : I) := QuotientGroup.mk' H (labelUnit b (l p))
  refine ⟨g,fun p => by simp only [g,FourierCover.data,hembed],fun a => D.twists g a ?_⟩
  intro ψ ξ
  let v (i : I) := ψ (Additive.ofMul (g i)⁻¹)
  have hv (i) : ‖v i‖ = 1 := by
    change ‖ψ (Additive.ofMul ((g i)⁻¹))‖ = 1
    exact AddChar.norm_apply ψ (Additive.ofMul ((g i)⁻¹))
  have he (i : I) (hp : IsUnit (reduceLabel K b (l i))) :
      quotientCharacter H ψ (reduceLabel K b (l i)) = v i := by
    have h := quotientCharacter_unit H ψ (labelUnit b (l i))
    have hu : (labelUnit b (l i)).val = reduceLabel K b (l i) := by
      rw [labelUnit,dite_eq_left hp]
      exact hp.unit_spec
    rw [hu] at h
    exact h
  have hχ (i) : ‖D.data.χ ξ i‖ ≤ L := by
    change ‖coeff μ D.v ξ * (ξ (D.P i):ℂ) * (D.a i:ℂ)‖ ≤ L
    rw [norm_mul,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (D.nonneg i)]
    exact (mul_le_of_le_one_left (D.nonneg i) (coeff_unit μ D.hv.mass ξ)).trans (hbound i)
  have h₁ := zero_extension_cost l hprime hinj hb (quotientCharacter H ψ)
    (D.data.χ ξ) hL hχ v hv he
  have h₂ := hchar (quotientCharacter H ψ) ξ
  have hmain : (if quotientCharacter H ψ = 1 then D.main ξ else 0) =
      principalPart D.main ψ ξ := by
    by_cases h : ψ = 0 <;> simp [quotientCharacter_eq_one_iff, principalPart, h]
  rw [hmain] at h₂
  have heq : ∑ i, amp μ D.v D.P (fun i => (D.a i:ℂ)*v i) ξ i =
      ∑ i, D.data.χ ξ i * v i := by
    change _ = ∑ i, amp μ D.v D.P (fun i => (D.a i:ℂ)) ξ i * v i
    simp only [amp,mul_assoc]
  refine le_trans (le_of_eq (congrArg norm heq)) (h₁.trans ?_)
  linarith only [h₂,hcost]

end SarnakK.PrimeTransfer.ArchPeriod
