module

public import SarnakK.QuotientTwist

/-!
# Expansion in a finite abelian quotient

Only the trivial character carries a main term. For each individual
character the pair kernel may have negative entries. Positivity is
used after the sum over the full dual, where it follows from the
original smoothing and orthogonality of finite characters.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Frequency
open MeasureTheory
open scoped Classical BigOperators

variable {Ω I J G V : Type} [CommGroup G] [Fintype G] [Fintype I] [MeasurableSpace Ω]
    {μ : Measure Ω} {A : Finset V} {E : Finset ((↥A × J) × (↥A × J))}
    {Y N C W e : ℝ}

abbrev DualLabels (G : Type) [CommGroup G] := AddChar (Additive G) ℂ

def principalPart (v : Ω → ℝ) (ψ : DualLabels G) : Ω → ℝ :=
  if ψ = 0 then v else 0

structure TwistInput (D : EdgeData μ I E Y N C W e) (a : ↥A → G) (g : I → G) : Prop where
  prime : ∀ (ψ : DualLabels G) ξ,
    ‖∑ p, twist D.χ (fun i => (g i)⁻¹) ψ ξ p‖ ≤ principalPart D.main ψ ξ + e
  pairInt : ∀ x y p q ψ, Integrable (fun ξ => D.w ξ *
    pairPhase (twist D.z a ψ) (twist D.χ (fun i => (g i)⁻¹) ψ) x y p q ξ) μ
  densityInt : ∀ ψ, Integrable (primeDensity D.w (twist D.χ (fun i => (g i)⁻¹) ψ)) μ
  separated : ∀ ψ x y, x ≠ y → kernel μ (phase (twist D.z a ψ)) D.b x y = 0

structure TwistData (D : EdgeData μ I E Y N C W e) (a : ↥A → G) (g : I → G) : Prop
    extends TwistInput D a g where
  matchEdge : ∀ x y p q, ((x,q),(y,p)) ∈ E → g (D.embed q) * a x = g (D.embed p) * a y

variable (D : EdgeData μ I E Y N C W e) (a : ↥A → G) (g : I → G)
    (T : TwistData D a g)

def twistedKernel (ψ : DualLabels G) (x y : ↥A) : ℝ :=
  kernel μ (phase (twist D.z a ψ))
    (primeDensity D.w (twist D.χ (fun i => (g i)⁻¹) ψ)) x y

include T in
theorem twisted_cover (x y : ↥A) :
    (Fintype.card G : ℝ) * (Y / N ^ 2 * (Overlap.edgeCount E (fun s => s.1.val) x.val y.val : ℝ))
      ≤ ∑ ψ, twistedKernel D a g ψ x y := by
  let F (p q : I) := ∑ ψ, pairWeight μ (twist D.z a ψ) (twist D.χ (fun i => (g i)⁻¹) ψ)
    D.w x y p q
  have h (p q : I) : F p q = if g q * a x = g p * a y then
      (Fintype.card G : ℝ) * pairWeight μ D.z D.χ D.w x y p q else 0 :=
    twist_pairWeight D.z D.χ a g D.w x y p q (T.pairInt x y p q)
  have hpos (p q : I) : 0 ≤ F p q := by
    rw [h]
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (D.pairPos _ _ _ _)
    · exact le_rfl
  have he (p q : J) (hxy : ((x,q),(y,p)) ∈ E) :
      (Fintype.card G : ℝ) * (Y / N ^ 2) ≤ F (D.embed p) (D.embed q) := by
    rw [h, ite_eq_left (T.matchEdge x y p q hxy)]
    exact mul_le_mul_of_nonneg_left (D.cover x y p q hxy) (Nat.cast_nonneg _)
  rw [← mul_assoc]
  apply (Overlap.edge_double_sum_injective E x y D.embed D.embed.injective F hpos he).trans_eq
  unfold F
  have hswap (p : I) : (∑ q, ∑ ψ, pairWeight μ (twist D.z a ψ)
      (twist D.χ (fun i => (g i)⁻¹) ψ) D.w x y p q) =
      ∑ ψ, ∑ q, pairWeight μ (twist D.z a ψ)
        (twist D.χ (fun i => (g i)⁻¹) ψ) D.w x y p q := Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ψ _ => pair_integral _ _ _ _ _ (fun p q => T.pairInt x y p q ψ)

include T in
theorem twist_estimate (hY : 0 < Y) (ψ : DualLabels G) :
    ∃ F : ↥A → ↥A → ℝ,
      (∀ x y, twistedKernel D a g ψ x y ≤ (if ψ = 0 then C else 0) + F x y) ∧
      (∀ f : ↥A → ℝ, |(1 / Y) * ∑ x, f x * RobustSet.step (1 / Y) F f x| ≤
        (1 / Y) * (2 * e ^ 2) * W * ((1 / Y) * ∑ x, f x ^ 2)) := by
  let B := principalPart D.main ψ
  have hi : Integrable (fun ξ => 2 * D.w ξ * B ξ ^ 2) μ ∧
      (∫ ξ, 2 * D.w ξ * B ξ ^ 2 ∂μ) ≤ (if ψ = 0 then C else 0) := by
    by_cases hp : ψ = 0
    · simpa [B,principalPart,hp] using And.intro D.mainInt D.totalMain
    · simp [B,principalPart,hp]
  have hd : 0 ≤ 2 * e ^ 2 := by positivity
  have hl (ξ : Ω) : primeDensity D.w (twist D.χ (fun i => (g i)⁻¹) ψ) ξ ≤
      2 * D.w ξ * B ξ ^ 2 + 2 * e ^ 2 * D.b ξ :=
    (prime_density_bound _ D.w B D.nonneg (T.prime ψ) ξ).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (D.upper ξ) hd))
  exact character_comparison _ (twist_meas D.z a ψ D.meas) (twist_unit D.z a ψ D.unit)
    (show 0 ≤ 1 / Y by positivity) hd (T.densityInt ψ) hi.1 D.smoothInt
    (fun ξ => mul_nonneg (D.nonneg ξ) (sq_nonneg _))
    (fun ξ => mul_nonneg (mul_nonneg (by norm_num) (D.nonneg ξ)) (sq_nonneg _))
    (fun ξ => (D.nonneg ξ).trans (D.upper ξ)) hl hi.2 D.totalSmooth
    (T.separated ψ) (twistedKernel D a g ψ) (fun _ _ => le_rfl)

end SarnakK.Frequency
