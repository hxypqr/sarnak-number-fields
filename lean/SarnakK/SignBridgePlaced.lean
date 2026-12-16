module

public import SarnakK.SignBridgeFour
public import SarnakK.SignBridgeChoose

/-!
# From placed row models to a single weighted descent

The numerical Gram bounds can be obtained uniformly in the placement.
Only the row identities, conditioning estimates and representations
by bounded words must be supplied at each candidate.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent
open OrdinaryLaw
open scoped Classical NumberField BigOperators

variable {K α I J : Type} [Field K] [NumberField K] {e : Coordinates K}
    {P k : ℕ} [Fintype α] [Fintype I] [Fintype J]
    {T : Finset (𝓞 K)} {X B : ℝ}

def PlacedRows (Z : GramBoxes e P k) (V : ∀ a, AuxiliaryBands α (2^Z.m a) T)
    (X B : ℝ) (w f : I × J → ℝ) (S : Set (J → ℂ))
    (δ : ℝ) (m : ℕ) (ε c : ℝ) (long : ℝ → Prop) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (Y : Z.Placement T X B β),
    let E := EuclideanSpace ℝ β
    ∃ L : EuclideanSpace ℝ (I × J) →ₗᵢ[ℝ] E,
    let x := L (weightMap w (unitVector f))
    (∀ t, Y.R (L t) = L (weightMap w t)) ∧
    ∀ i : α, ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ)
      (U : DilationBand ι E) (Q : DilationBand κ E)
      (M R : E → E) (Test : ℕ → E → Prop),
    (∀ (a : I → ℂ) (φ : I → J → ℂ), (∀ j, ‖a j‖ ≤ 1) → (∀ j, φ j ∈ S) →
      Test 0 (L (rowVector a φ))) ∧
    ∀ n < m, ∀ A, Test n A → δ / 2 ≤ score x Y.R A →
      Nonempty (MarkedRows U Q M R x Y.R A (Test (n+1)) long ε c
        (fun t => Y.families V t i))

theorem PlacedRows.gramSteps [Nonempty I] [Nonempty J]
    {Z : GramBoxes e P k} {V : ∀ a, AuxiliaryBands α (2^Z.m a) T}
    {w f : I × J → ℝ} {S : Set (J → ℂ)} {δ ε c F : ℝ} {m : ℕ}
    {long : ℝ → Prop} (h : PlacedRows Z V X B w f S δ m ε c long)
    (hc : 0 < c) (hw : ∀ u, 0 ≤ w u) (hf : ∀ u, |f u| ≤ 1)
    (hF : ∀ i, (𝔼 j, w (i,j)) ≤ F)
    (hg : ∀ {β : Type} [Fintype β] (Y : Z.Placement T X B β) (x : EuclideanSpace ℝ β),
      ‖x‖^2 ≤ F → GramBounds Finset.univ (Y.families V) x ((ε/2)/c)) :
    GramSteps w f S δ m ε long := by
  obtain ⟨β,fin,Y,L,hL,steps⟩ := h
  have hnorm : ‖L (weightMap w (unitVector f))‖^2 ≤ F := by
    rw [L.norm_map]
    refine (unitVector_energy_le f w hf hw).trans ?_
    rw [average_rows]
    exact (Finset.expect_le_expect fun i _ => hF i).trans_eq (Fintype.expect_const _)
  exact ⟨α,β,fin,L,Y.R,Finset.univ,Y.families V,c,hL,hc,hg Y _ hnorm,
    fun i _ => steps i⟩

end SarnakK.WeightedDescent
