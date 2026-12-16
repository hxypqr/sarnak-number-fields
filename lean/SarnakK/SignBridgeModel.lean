module

public import SarnakK.SignBridgeOperator
public import SarnakK.SignBridgeDescent

/-!
# A change of length from two finite dilation bands

The upper test is obtained from conditional row means. Their mixed
moments are compared only for distinct labels. The transfer across
bands is an exact identity after inserting the opposite marks, so only
three single Gram estimates occur. The last scalar estimate is left
to the cancellation theorem at the longer length.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent
open scoped Classical

variable {ι κ E : Type} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure RowModel (P : DilationBand ι E) (Q : DilationBand κ E)
    (M R : E → E) (X : E) (D : E →+ E)
    (a : E) (next : E → Prop) (long : ℝ → Prop) (ε : ℝ) where
  g : ι → E
  d : E
  w : ℝ
  G : ℝ
  L : ℝ
  τ : ℝ
  accuracy : 0 < τ
  budget : 2*L*τ ≤ ε
  transfer : score X D (P.lower a) = score X D (M a)
  crossing : score X D (R (P.lower d)) = score X D (M (Q.lower d))
  remove : |‖D (P.lower a)‖^2 - ‖P.lower a‖^2| ≤ ε
  distinct : ∀ i j, i ≠ j → inner ℝ (P.push i a) (P.push j a) =
    inner ℝ (P.pull j a) (P.pull i a)
  small : ∀ i, P.w i ≤ w
  pullBound : ∀ i, ‖P.pull i a‖^2 ≤ G
  meanBound : ∀ i, ‖g i‖^2 ≤ G
  pairs : |P.mixed g - P.mixed (fun i => P.push i a)| + w*G ≤ ε
  condition : |inner ℝ (P.upper a) (P.mean g) - ‖P.mean g‖^2| ≤ ε
  size : ‖a‖ ≤ L
  meanSize : ‖d‖ + ‖P.mean g‖ ≤ 2*L
  approximate : ‖d - P.mean g‖ ≤ τ
  errorLabel : |P.energy (d - P.mean g) - ‖d - P.mean g‖^2| ≤ τ^2
  label : |P.energy d - ‖d‖^2| ≤ ε
  longer : long (score X D (Q.lower d))
  closed : next (a - P.lower d)

structure ConditionalRows (P : DilationBand ι E) (Q : DilationBand κ E)
    (M R : E → E) (X : E) (D : E →+ E)
    (a : E) (next : E → Prop) (long : ℝ → Prop) (ε : ℝ)
    extends RowModel P Q M R X D a next long ε where
  gram : |score X D (a - M a)| ≤ ε
  first : |score X D (P.lower d - R (P.lower d))| ≤ ε/2
  second : |score X D (Q.lower d - M (Q.lower d))| ≤ ε/2

theorem ConditionalRows.toUpper {P : DilationBand ι E} {Q : DilationBand κ E}
    {M R : E → E} {X : E} {D : E →+ E}
    {a : E} {next : E → Prop} {long : ℝ → Prop} {ε : ℝ}
    (h : ConditionalRows P Q M R X D a next long ε)
    (hl : ∀ v, long v → |v| ≤ ε) :
    Nonempty (Upper X D P.lower Q.lower P.energyVector a next ε) := by
  refine ⟨⟨P.upper a,P.mean h.g,h.d,?_,h.remove,
    P.model h.distinct h.small h.pullBound h.meanBound h.pairs,h.condition,
    P.slice a h.d,P.approx_pair h.accuracy h.budget h.size h.approximate h.errorLabel,
    ?_,?_,?_,?_,hl _ h.longer,h.closed⟩⟩
  · rw [h.transfer]
    simpa only [score,map_sub,inner_sub_right] using h.gram
  · rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hs := (abs_norm_sub_norm_le h.d (P.mean h.g)).trans h.approximate
    exact (mul_le_mul h.meanSize hs (abs_nonneg _)
      ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans h.meanSize)).trans h.budget
  · rw [P.energyVector_norm]
    exact h.label
  · rw [P.energyVector_norm]
    exact P.jensen _
  · have h₁ := h.first
    have h₂ := h.second
    simp only [score,map_sub,inner_sub_right] at h₁ h₂
    have ht := h.crossing
    unfold score at ht ⊢
    exact abs_le.mpr (by
      constructor <;> linarith only [ht,(abs_le.mp h₁).1,(abs_le.mp h₁).2,
        (abs_le.mp h₂).1,(abs_le.mp h₂).2])

variable {I J : Type} [Fintype I] [Fintype J]

def ConditionalSteps (w f : I × J → ℝ) (S : Set (J → ℂ)) (δ : ℝ) (m : ℕ)
    (ε : ℝ) (long : ℝ → Prop) : Prop :=
  ∃ (β ι κ : Type) (_ : Fintype β) (_ : Fintype ι) (_ : Fintype κ),
    let E := EuclideanSpace ℝ β
    ∃ (L : EuclideanSpace ℝ (I × J) →ₗᵢ[ℝ] E) (D : E →+ E)
      (P : DilationBand ι E) (Q : DilationBand κ E)
      (M R : E → E) (Test : ℕ → E → Prop),
    let X := L (weightMap w (unitVector f))
    (∀ t, D (L t) = L (weightMap w t)) ∧
    (∀ (a : I → ℂ) (φ : I → J → ℂ), (∀ i, ‖a i‖ ≤ 1) → (∀ i, φ i ∈ S) →
      Test 0 (L (rowVector a φ))) ∧
    ∀ n < m, ∀ A, Test n A → δ / 2 ≤ score X D A →
      Nonempty (ConditionalRows P Q M R X D A (Test (n+1)) long ε)

theorem ConditionalSteps.descent {w f : I × J → ℝ} {S : Set (J → ℂ)} {δ ε : ℝ}
    {m : ℕ} {long : ℝ → Prop} (h : ConditionalSteps w f S δ m ε long)
    (hl : ∀ v, long v → |v| ≤ ε) : BandSteps w f S δ m ε := by
  obtain ⟨β,ι,κ,fβ,fι,fκ,L,D,P,Q,M,R,Test,hD,ht,hs⟩ := h
  refine ⟨β,fβ,L,D,P.lower,Q.lower,P.energyVector,Test,hD,ht,?_⟩
  intro n hn a h₁ h₂
  obtain ⟨hrow⟩ := hs n hn a h₁ h₂
  exact hrow.toUpper hl

end SarnakK.WeightedDescent
