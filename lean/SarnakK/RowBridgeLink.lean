module

public import SarnakK.LawEntropySigned
public import SarnakK.RowBridgeMark

/-!
# A divided row from the upper window to the fixed lower dictionary
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit CellLaw
open scoped Classical BigOperators

variable {K V J : Type} [Field K] [NumberField K] [Fintype V] [Fintype J]
    {e : Coordinates K} {Ω Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {μ ρ : Measure (TimedOrbit K)} {v : V → 𝓞 K} {u : J → 𝓞 K}
    {η : ℝ} {m : Ideal (𝓞 K)}
local notation "Y" => TimedOrbit K

/-- The inverse image is only required to lie inside the lower window.
The single scalar factor allows enlargement of both the sites and the
time domain. -/
structure RowLink (e : Coordinates K) (Ω Ψ : Set (Fin (Module.finrank ℚ K) → ℝ))
    (μ ρ : Measure (TimedOrbit K)) (v : V → 𝓞 K) (u : J → 𝓞 K) (η : ℝ)
    (m : Ideal (𝓞 K)) where
  a : 𝓞 K
  chart : RowCover m a v u
  inside : (timeMul e a) ⁻¹' Ω ⊆ Ψ
  ratio : (μ.real Set.univ)⁻¹ * ((Ideal.absNorm m : ℝ)^2 * Fintype.card J /
    Fintype.card V) ≤ η * (ρ.real Set.univ)⁻¹

variable (D : Finset (J → ℝ)) (L : RowLink e Ω Ψ μ ρ v u η m)

def RowLink.word (w : ↥D) : V → ℝ := signedRow L.chart w.val

def RowLink.pick (g : Y → J → ℝ) (hmem : ∀ y, g y ∈ D) : Y → ↥D :=
  signedPick e L.chart D g hmem

theorem RowLink.word_bound (hD : ∀ w ∈ D, ∀ i, |w i| ≤ 1)
    (w : ↥D) (x : V) : |L.word D w x| ≤ 1 :=
  signedRow_bound L.chart w.val (hD _ w.property) x

omit [Fintype V] [NumberField K] in
theorem publicWeights_le {q : Ideal (𝓞 K)} [Fintype (𝓞 K ⧸ q)]
    (v : V → 𝓞 K) (W : (𝓞 K ⧸ q) → ℝ) (hw : (𝔼 b, W b) ≤ 1) (x : V) :
    (𝔼 b, publicWeights q v W b x) ≤ 1 :=
  (Fintype.expect_equiv (Equiv.addRight (Ideal.Quotient.mk q (v x)))
    (fun b => publicWeights q v W b x) W (fun _ => rfl)).trans_le hw

omit [NumberField K] in
theorem row_period_ne {I : Type} [Fintype I] {q : Ideal (𝓞 K)} {p : I → Ideal (𝓞 K)}
    (hq : q ≠ ⊥) (hn : ∀ i, p i ≠ ⊥) (hc : ∀ i, IsCoprime q (p i))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j))) :
    (q ⊓ ⨅ i, p i) ≠ ⊥ := by
  rw [IdealLaw.level_eq_product q p hc hp]
  exact mul_ne_zero hq (Finset.prod_ne_zero_iff.mpr fun i _ => hn i)

end SarnakK.OrdinaryLaw
