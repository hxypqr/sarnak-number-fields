module

public import SarnakK.EmbeddingPowers
public import SarnakK.TerminalMatrix
public import SarnakK.ClosedComparison

/-!
# The denominator of the closed relation

An injective system of monomial coordinates suffices. The absolute
norm separates the two products at every coordinate, so the integer
determinant used in the denominator is nonzero.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Closure
open Matrix SarnakK.ColourMatrix
open scoped NumberField BigOperators

variable {K L ι κ : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsScalarTower ℚ K L]
    [Fintype ι] [DecidableEq ι]

theorem separated_det {d : ℕ} (hd : 0 < d) (A : 𝓞 K → Matrix ι ι ℤ)
    (u : (ι → L) → κ → L) (hu : Function.Injective u)
    (σ : κ → Fin d → L ≃ₐ[ℚ] L)
    (hs : ∀ a x i, u ((A a).map (Int.castRingHom L) *ᵥ x) i =
      monomialValue (σ i) a * u x i)
    {R S : 𝓞 K} (hne : Ideal.absNorm (Ideal.span {R}) ≠ Ideal.absNorm (Ideal.span {S})) :
    (A R - A S).det ≠ 0 := by
  let f := Int.castRingHom L
  let T : 𝓞 K → (ι → L) →+ (ι → L) := fun a => (f.mapMatrix (A a)).mulVecLin.toAddMonoidHom
  have hinj := closed_injective hd T u hu σ hs hne
  have hi : Function.Injective (f.mapMatrix (A R - A S)).mulVec := by
    intro x y he
    rw [map_sub, sub_mulVec, sub_mulVec] at he
    exact hinj he
  have hu' := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)
  rw [← f.map_det] at hu'
  intro he
  exact hu'.ne_zero (by rw [he,map_zero])

theorem vertex_decomposition {d : ℕ} (hd : 0 < d)
    {A : 𝓞 K → Matrix ι ι ℤ} (hA : ColourMatrix A d)
    (u : (ι → L) → κ → L) (hu : Function.Injective u)
    (σ : κ → Fin d → L ≃ₐ[ℚ] L)
    (hs : ∀ a x i, u ((A a).map (Int.castRingHom L) *ᵥ x) i =
      monomialValue (σ i) a * u x i)
    (M R S : 𝓞 K) (x : ι → ℝ) {C H : ℝ} (hc : 0 ≤ C)
    (hne : Ideal.absNorm (Ideal.span {R}) ≠ Ideal.absNorm (Ideal.span {S}))
    (hadj : ∀ i, (∑ j, |((A R - A S).adjugate i j : ℝ)|) ≤ C)
    (hclosed : ∃ b : ι → ℤ, ∃ e : ι → ℝ, applyReal (A R - A S) x =
      column (A M *ᵥ b) + e ∧ ‖e‖ ≤ H) :
    ∃ v w : ι → ℝ, (A R - A S).det ≠ 0 ∧
      ColourMatrix.IntegralOver (A R - A S).det v ∧
      x = applyReal (A M) v + w ∧ ‖w‖ ≤ C * H := by
  have hdet := separated_det hd A u hu σ hs hne
  obtain ⟨v,w,hv,hw⟩ := terminal_decomposition hA M R S x hdet hc hadj hclosed
  exact ⟨v,w,hdet,hv,hw⟩

end SarnakK.Closure
