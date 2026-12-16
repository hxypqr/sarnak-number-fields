module

public import SarnakK.MessageError

/-!
# The finite entropy step of the ordinary recovery argument

One public-independent subset of the messages is enough. The output
is bounded and is constant on each fiber of its revealed message
tuple. The error is the root mean squared error with respect to the
original site masses, with the probability of the public atom included
in those masses.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Information
open scoped Classical

variable {B D V X : Type} [Fintype B] [Fintype D] [Fintype V] [Fintype X]
    {L : D → Type} [∀ d, Fintype (L d)] [∀ d, Nonempty (L d)]
    {m : B → V → ℝ} {q : B → V → D → ℝ} {β : ℝ}

def budget (ω : B → D → ℝ) (c : D → ℝ) (θ : ℝ) : ℝ :=
  (∑ b, ∑ d, ω b d * c d) / θ

set_option maxHeartbeats 1200000 in
theorem entropy_step (h : RowLaw m q β)
    (p : B → X → ℝ) (a : ∀ d, B → X → L d)
    (hp : ∀ b x, 0 ≤ p b x) (h1 : ∀ b, ∑ x, p b x = 1)
    (ω : B → D → ℝ) (hw : ∀ b d, 0 ≤ ω b d)
    (hcover : ∀ b d j, d ≠ j → pairMass (rowWeights m q) b d j ≤ ω b d)
    (c : D → ℝ) (hc : ∀ d, Real.log (Fintype.card (L d)) ≤ c d)
    {θ : ℝ} (ht : 0 < θ) :
    ∃ G : Finset D, (∑ d ∈ G, c d) ≤ θ * ∑ d, c d ∧
      ∀ f : ∀ d, B → V → L d → ℝ, (∀ d b v y, |f d b v y| ≤ 1) →
      ∃ C : B → V → X → ℝ, (∀ b v x, |C b v x| ≤ 1) ∧
        (∀ b v x y, observed a b G x = observed a b G y → C b v x = C b v y) ∧
        ∀ Y : B → V → X → ℝ, Real.sqrt (mse p m Y C) ≤
          Real.sqrt (messageError p m q a f Y) +
            2 * Real.sqrt β + Real.sqrt (Real.sqrt (8 * budget ω c θ)) := by
  obtain ⟨G,hG,hI⟩ := finite_message_selection p a hp h1 ω hw c hc ht
  refine ⟨G,hG,fun f hf => ?_⟩
  let A := compressed p a f q G
  let C (b : B) (v : V) (x : X) := if m b v = 0 then 0 else A b v x
  have hC (b : B) (v : V) (x : X) : |C b v x| ≤ 1 := by
    unfold C
    split
    · norm_num
    rename_i hn
    have hq := (h.normalized b v).resolve_left hn
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hq.le)
    refine Finset.sum_le_sum fun d _ => ?_
    rw [abs_mul,abs_of_nonneg (h.nonneg b v d)]
    exact mul_le_of_le_one_right (h.nonneg b v d)
      (reading_bound _ _ _ (hp b) _ (hf d b v) x)
  refine ⟨C,hC,?_,?_⟩
  · intro b v x y hxy
    unfold C A
    rw [compressed_congr p a f q G b v hxy]
  intro Y
  have hpair := pair_loss_bound p a hp h1 f hf (rowWeights m q)
    (fun b v d j => mul_nonneg (mul_nonneg (h.mass b v) (h.nonneg b v d)) (h.nonneg b v j))
    ω hw hcover G h.diagonal_pairs h.total_pairs hI
  have hsame : mse p m (rowMean a f q) C = mse p m (rowMean a f q) A := by
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases he : m b v = 0 <;> simp [C,he]
  let t := 2 * Real.sqrt β + Real.sqrt (Real.sqrt (8 * budget ω c θ))
  have hB : mse p m (rowMean a f q) C ≤ t^2 := by
    rw [hsame]
    unfold A
    rw [mse_eq_pairLoss]
    refine hpair.trans ?_
    change 4 * β + Real.sqrt (8 * budget ω c θ) ≤ _
    unfold t
    rw [add_sq,mul_pow,Real.sq_sqrt h.beta,Real.sq_sqrt (Real.sqrt_nonneg _)]
    nlinarith only [mul_nonneg (Real.sqrt_nonneg β)
      (Real.sqrt_nonneg (Real.sqrt (8 * budget ω c θ)))]
  have he : 0 ≤ messageError p m q a f Y := by
    exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun v _ =>
      Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (h.mass b v) (hp b x))
        (Finset.sum_nonneg fun d _ => mul_nonneg (h.nonneg b v d) (sq_nonneg _))
  rw [add_assoc]
  exact mse_triangle p m hp h.mass Y (rowMean a f q) C (Real.sqrt_nonneg _)
    (by unfold t; positivity : 0 ≤ t)
    ((h.jensen p hp a f Y).trans_eq (Real.sq_sqrt he).symm) hB

end SarnakK.Information
