module

public import SarnakK.LawEntropyVariance

/-!
# The entropy step for general samples

No independence, countability or atomicity assumption on the law of the
samples is used. Only the record and messages take values in finite sets.
The same selected subtuple works for all readings and all square-integrable
targets, and the decoder is a table on that subtuple and the public record.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Information
open MeasureTheory
open scoped Classical

variable {Ω B V D : Type} [MeasurableSpace Ω] [Fintype B] [Fintype V] [Fintype D]
  {L : D → Type} [∀ d, Fintype (L d)] [∀ d, Nonempty (L d)]

omit [Fintype B] [Fintype V] [Fintype D] [∀ d, Fintype (L d)] in
theorem reveal_decoder (G : Finset D) (T : B → V → (∀ d, L d) → ℝ)
    (ht : ∀ b v x, |T b v x| ≤ 1)
    (he : ∀ b v (x y : ∀ d, L d), (fun i : ↥G => x i.val) = (fun i : ↥G => y i.val) →
      T b v x = T b v y) :
    ∃ C : B → V → (∀ i : ↥G, L i.val) → ℝ, (∀ b v x, |C b v x| ≤ 1) ∧
      ∀ b v (x : ∀ d, L d), C b v (fun i => x i.val) = T b v x := by
  let extend (z : ∀ i : ↥G, L i.val) (d : D) : L d :=
    if h : d ∈ G then z ⟨d,h⟩ else Classical.arbitrary (L d)
  refine ⟨fun b v z => T b v (extend z),fun b v z => ht b v (extend z),?_⟩
  intro b v x
  apply he
  funext i
  simp [extend,i.property]

set_option maxHeartbeats 1600000 in
theorem law_entropy_step (μ : Measure Ω) [IsFiniteMeasure μ]
    (u : Ω → B) (a : Ω → ∀ d, L d) (hm : ∀ b x, MeasurableSet (jointCell u a b x))
    (π : B → V → D → ℝ) (hπ : ∀ b v d, 0 ≤ π b v d)
    (ht : (∫ s, ∑ v, ∑ d, π (u s) v d ∂μ) ≤ 1)
    {β : ℝ} (hb : 0 ≤ β) (hcap : ∀ b v d, rowFraction π b v d ≤ β)
    (ω : B → D → ℝ) (hw : ∀ b d, 0 ≤ ω b d)
    (hcover : ∀ b d j, d ≠ j → (∑ v, π b v d * rowFraction π b v j) ≤ ω b d)
    (c : D → ℝ) (hc : ∀ d, Real.log (Fintype.card (L d)) ≤ c d)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ G : Finset D, (∑ d ∈ G, c d) ≤ θ * ∑ d, c d ∧
      ∀ f : ∀ d, B → V → L d → ℝ, (∀ d b v y, |f d b v y| ≤ 1) →
      ∃ C : B → V → (∀ i : ↥G, L i.val) → ℝ, (∀ b v x, |C b v x| ≤ 1) ∧
        ∀ Y : V → Ω → ℝ, (∀ v, Integrable (Y v) μ) →
          (∀ v, Integrable (fun s => (Y v s)^2) μ) →
          Real.sqrt (∫ s, ∑ v, siteMass π (u s) v *
            (Y v s - C (u s) v (fun i => a s i.val))^2 ∂μ) ≤
          Real.sqrt (∫ s, ∑ v, ∑ d, π (u s) v d *
            (Y v s - f d (u s) v (a s d))^2 ∂μ) +
          2 * Real.sqrt β + Real.sqrt (Real.sqrt
            (8 * ((∫ s, ∑ d, ω (u s) d * c d ∂μ) / θ))) := by
  let X := ∀ d, L d
  let p := atomLaw μ u a
  let m := jointMass (publicMass μ u a) π
  let q := rowFraction π
  let w (b : B) (d : D) := publicMass μ u a b * ω b d
  let A (d : D) (_ : B) (x : X) := x d
  have hr : RowLaw m q β := atomic_row_law μ u a π hπ hm ht hb hcap
  have hp : ∀ b x, 0 ≤ p b x := atomLaw_nonneg μ u a
  have h1 : ∀ b, ∑ x, p b x = 1 := atomLaw_sum μ u a
  have hW (b : B) (d : D) : 0 ≤ w b d :=
    mul_nonneg (publicMass_nonneg μ u a b) (hw b d)
  have hpair : ∀ b d j, d ≠ j → pairMass (rowWeights m q) b d j ≤ w b d :=
    atomic_pair_cover π hπ _ (publicMass_nonneg μ u a) ω hcover
  have hbudget : budget w c θ = (∫ s, ∑ d, ω (u s) d * c d ∂μ) / θ := by
    rw [integral_publicMass μ u a hm (fun b => ∑ d, ω b d * c d)]
    simp only [budget,w,Finset.mul_sum,mul_assoc]
  obtain ⟨G,hG,hf⟩ := entropy_step hr p A hp h1 w hW hpair c hc hθ
  refine ⟨G,hG,?_⟩
  intro f hbound
  obtain ⟨T,hT,he,herr⟩ := hf f hbound
  obtain ⟨C,hC,hCT⟩ := reveal_decoder G T hT he
  refine ⟨C,hC,?_⟩
  intro Y hy h2
  let Z := meanTable μ u a Y
  let P (b : B) (v : V) (x : X) (_ : D) := T b v x
  let R (b : B) (v : V) (x : X) (d : D) := f d b v (x d)
  have hmain : Real.sqrt (tableLoss p m q Z P) ≤ Real.sqrt (tableLoss p m q Z R) +
      (2 * Real.sqrt β + Real.sqrt (Real.sqrt (8 * budget w c θ))) := by
    rw [show tableLoss p m q Z P = mse p m Z T from constant_tableLoss hr p Z T,← add_assoc]
    exact herr Z
  have hv := sqrt_add_variance (tableLoss_nonneg hr hp Z P) (tableLoss_nonneg hr hp Z R)
    (tableVariance_nonneg μ u a π hπ Y) (by positivity) hmain
  have hP : (∫ s, ∑ v, siteMass π (u s) v *
        (Y v s - C (u s) v (fun i => a s i.val))^2 ∂μ) =
      tableLoss p m q Z P + tableVariance μ u a π Y := by
    refine Eq.trans ?_ (integrated_tableLoss μ u a hm π hπ Y hy h2 P)
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hCT (u s) v (a s),siteMass,Finset.sum_mul]
  rw [hP,← hbudget,add_assoc]
  have hR : (∫ s, ∑ v, ∑ d, π (u s) v d *
        (Y v s - f d (u s) v (a s d))^2 ∂μ) =
      tableLoss p m q Z R + tableVariance μ u a π Y :=
    integrated_tableLoss μ u a hm π hπ Y hy h2 R
  rw [hR]
  exact hv

end SarnakK.Information
