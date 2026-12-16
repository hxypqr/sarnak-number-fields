module

public import SarnakK.FinitePinsker
public import SarnakK.PosteriorTest

/-!
# Mean-square gains after revealing one more message

The selection is made before the bounded readings are specified.
The reading for each ordered pair may depend on both messages'
indices and the public atom. Its mean is computed from the message
posterior given the revealed tuple.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Information
open scoped Classical

variable {A X O R : Type} [Fintype A] [Fintype X]

def reading (p : X → ℝ) (a : X → A) (o : X → O) (f : A → ℝ) (x : X) : ℝ :=
  ∑ v, posterior p a o x v * f v

theorem projection_gain (p : X → ℝ) (a : X → A) (o : X → O) (r : X → R)
    (hp : ∀ y, 0 ≤ p y) (hr : ∀ x y, r x = r y → o x = o y)
    (f : A → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    (∑ x, p x * (reading p a r f x - reading p a o f x) ^ 2) ≤
      2 * (conditionalEntropy p a o - conditionalEntropy p a r) := by
  rw [entropy_decrement p a o r hp hr,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases (hp x).eq_or_lt with h|h
  · simp [← h]
  let P := posterior p a r x
  let Q := posterior p a o x
  have hi := posterior_law p a r hp h
  have hj := posterior_law p a o hp h
  have hpin := finite_pinsker P Q hi.1 hj.1 (posterior_positive p a o r hp hr h) hi.2 hj.2
  have ht : |reading p a r f x - reading p a o f x| ≤ ∑ i, |P i - Q i| := by
    unfold reading
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← sub_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf i)
  rw [mul_left_comm (2:ℝ) (p x)]
  apply mul_le_mul_of_nonneg_left _ h.le
  exact (sq_le_sq.mpr (ht.trans (le_abs_self _))).trans hpin

variable {B D : Type} [Fintype B] [Fintype D]
    {L : D → Type} [∀ d, Fintype (L d)] [∀ d, Nonempty (L d)]

def observed (a : ∀ d, B → X → L d) (b : B) (G : Finset D) (x : X) (i : ↥G) : L i.val :=
  a i.val b x

omit [Fintype X] [Fintype B] [Fintype D] [∀ d, Fintype (L d)] [∀ d, Nonempty (L d)] in
theorem observed_refines (a : ∀ d, B → X → L d) (b : B) (G : Finset D) (j : D)
    (x y : X) (he : observed a b (insert j G) x = observed a b (insert j G) y) :
    observed a b G x = observed a b G y := by
  funext i
  exact congrFun he ⟨i.val,Finset.mem_insert_of_mem i.property⟩

def meanGain (p : B → X → ℝ) (a : ∀ d, B → X → L d) (b : B) (G : Finset D)
    (j d : D) (f : L d → ℝ) : ℝ :=
  ∑ x, p b x * (reading (p b) (a d b) (observed a b (insert j G)) f x -
    reading (p b) (a d b) (observed a b G) f x) ^ 2

omit [Fintype B] [Fintype D] [∀ d, Nonempty (L d)] in
theorem meanGain_le (p : B → X → ℝ) (a : ∀ d, B → X → L d) (hp : ∀ b x, 0 ≤ p b x)
    (b : B) (G : Finset D) (j d : D) (f : L d → ℝ) (hf : ∀ v, |f v| ≤ 1) :
    meanGain p a b G j d f ≤
      2 * (messageEntropy p a b d G - messageEntropy p a b d (insert j G)) :=
  projection_gain (p b) (a d b) _ _ (hp b) (observed_refines a b G j) f hf

theorem select_projections (p : B → X → ℝ) (a : ∀ d, B → X → L d)
    (hp : ∀ b x, 0 ≤ p b x) (h1 : ∀ b, ∑ x, p b x = 1)
    (ω : B → D → ℝ) (hw : ∀ b d, 0 ≤ ω b d)
    (c : D → ℝ) (hc : ∀ d, Real.log (Fintype.card (L d)) ≤ c d)
    {θ : ℝ} (ht : 0 < θ) :
    ∃ G : Finset D, (∑ d ∈ G, c d) ≤ θ * ∑ d, c d ∧
      ∀ f : ∀ _ : D, B → ∀ d, L d → ℝ, (∀ j b d v, |f j b d v| ≤ 1) →
        (∑ j, ∑ b, ∑ d, ω b d * meanGain p a b G j d (f j b d)) ≤
          2 * ((∑ b, ∑ d, ω b d * c d) / θ) := by
  obtain ⟨G,hcost,hgain⟩ := finite_message_selection p a hp h1 ω hw c hc ht
  refine ⟨G,hcost,fun f hf => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hgain (by norm_num : (0:ℝ) ≤ 2))
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun d _ => ?_
  rw [mul_left_comm (2:ℝ) (ω b d)]
  exact mul_le_mul_of_nonneg_left (meanGain_le p a hp b G j d (f j b d) (hf j b d)) (hw b d)

end SarnakK.Information
