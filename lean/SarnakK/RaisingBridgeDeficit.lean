module

public import SarnakK.PosteriorTest

/-!
# Simultaneous residue deficits under a bounded observation

Multiply the marginal likelihood ratios inside each observation
fiber. The product is normalized under the independent reference law.
The density bound therefore controls its original mean on each fiber.
A logarithm charges only the log of the number of observations.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Real Information
open scoped Classical

variable {X Y O D : Type} [Fintype X] [Fintype Y]

omit [Fintype Y] in
theorem posterior_sample_pos (p : X → ℝ) (a : X → Y) (o : X → O)
    (hp : ∀ x, 0 ≤ p x) {x : X} (hx : 0 < p x) :
    0 < posterior p a o x (a x) := by
  refine div_pos ?_ (fiberMass_pos p o hp hx)
  have h := Finset.single_le_sum
    (f := fun y => if o y = o x then (if a y = a x then p y else 0) else 0)
    (fun y _ => by split_ifs <;> first | exact hp y | exact le_rfl)
    (Finset.mem_univ x)
  exact hx.trans_le (by simpa using h)

theorem log_average_bound (p f : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (h1 : ∑ x, p x = 1) (hf : ∀ x, 0 < p x → 0 < f x)
    {C : ℝ} (hc : 0 < C) (h : ∑ x, p x * f x ≤ C) :
    ∑ x, p x * log (f x) ≤ log C := by
  have h' : ∑ x, p x * (log (f x) - log C) ≤ ∑ x, p x * (f x / C - 1) := by
    refine Finset.sum_le_sum fun x _ => ?_
    rcases (hp x).eq_or_lt with h0|h0
    · simp [← h0]
    rw [← log_div (hf x h0).ne' hc.ne']
    exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hf x h0) hc)) h0.le
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul, mul_one,
    ← mul_div_assoc, ← Finset.sum_div] at h'
  linarith only [h', (div_le_one hc).mpr h]

def residueKL (p : X → ℝ) (a : X → Y) (o : X → O) (u : Y → ℝ) : ℝ :=
  ∑ x, p x * ∑ v, posterior p a o x v * log (posterior p a o x v / u v)

theorem residueKL_sample (p : X → ℝ) (a : X → Y) (o : X → O)
    (u : Y → ℝ) (hp : ∀ x, 0 ≤ p x) :
    residueKL p a o u = ∑ x, p x * log (posterior p a o x (a x) / u (a x)) := by
  refine posterior_transfer p a o hp (fun x v => log (posterior p a o x v / u v)) ?_
  intro x y h
  rw [posterior_congr p a o h]

theorem residueKL_nonneg (p : X → ℝ) (a : X → Y) (o : X → O)
    (u : Y → ℝ) (hp : ∀ x, 0 ≤ p x) (hu : ∀ y, 0 < u y)
    (hu1 : ∑ y, u y = 1) : 0 ≤ residueKL p a o u := by
  refine Finset.sum_nonneg fun x _ => ?_
  rcases (hp x).eq_or_lt with h|h
  · simp [← h]
  obtain ⟨hn,h1⟩ := posterior_law p a o hp h
  refine mul_nonneg h.le ?_
  exact (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans
    (hellinger_le_kl Finset.univ _ _ (fun v _ => hn v) (fun v _ => (hu v).le)
      (fun v _ _ => hu v) (h1.trans hu1.symm))

variable [Fintype D] {R : D → Type} [∀ d, Fintype (R d)]

/-- Domination of all product tests of reference mean one. -/
def ProductDensity (p : X → ℝ) (a : ∀ d, X → R d) (u : ∀ d, R d → ℝ) (C : ℝ) : Prop :=
  ∀ g : ∀ d, R d → ℝ, (∀ d v, 0 ≤ g d v) → (∀ d, ∑ v, u d v * g d v = 1) →
    ∑ x, p x * ∏ d, g d (a d x) ≤ C

set_option maxHeartbeats 900000 in
theorem total_residueKL [Fintype O] [Nonempty O] (p : X → ℝ)
    (a : ∀ d, X → R d) (u : ∀ d, R d → ℝ) (o : X → O)
    (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) (hu : ∀ d v, 0 < u d v)
    {C : ℝ} (hc : 0 < C) (hd : ProductDensity p a u C) :
    ∑ d, residueKL p (a d) o (u d) ≤ log C + log (Fintype.card O) := by
  let g (y : X) (d : D) (v : R d) := posterior p (a d) o y v / u d v
  let f (x : X) := ∏ d, g x d (a d x)
  have hg (x : X) (hx : 0 < p x) (d : D) : 0 < g x d (a d x) :=
    div_pos (posterior_sample_pos p (a d) o hp hx) (hu d _)
  have hcell (b : O) : ∑ x, (if o x = b then p x * f x else 0) ≤ C := by
    by_cases h : ∃ y, o y = b ∧ 0 < p y
    · obtain ⟨y,hy,hy'⟩ := h
      have hn (d : D) (v : R d) : 0 ≤ g y d v :=
        div_nonneg ((posterior_law p (a d) o hp hy').1 v) (hu d v).le
      have ho (d : D) : ∑ v, u d v * g y d v = 1 := by
        unfold g
        simp only [mul_div_cancel₀ _ (hu d _).ne']
        exact (posterior_law p (a d) o hp hy').2
      refine le_trans ?_ (hd (g y) hn ho)
      refine Finset.sum_le_sum fun x _ => ?_
      split
      · rename_i hx
        refine le_of_eq (congrArg (p x * ·) (Finset.prod_congr rfl fun d _ => ?_))
        unfold g
        rw [posterior_congr p (a d) o (hx.trans hy.symm)]
      · exact mul_nonneg (hp x) (Finset.prod_nonneg fun d _ => hn d _)
    have hz (x : X) : (if o x = b then p x * f x else 0) = 0 := by
      split
      · rename_i hx
        have he := le_antisymm (not_lt.mp fun ht => h ⟨x,hx,ht⟩) (hp x)
        rw [he,zero_mul]
      · rfl
    simpa only [hz,Finset.sum_const_zero] using hc.le
  have htotal : ∑ x, p x * f x ≤ C * Fintype.card O := by
    have hs := Finset.sum_le_sum (s := Finset.univ) fun b _ => hcell b
    rw [Finset.sum_comm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] at hs
    simpa only [Finset.sum_ite_eq,Finset.mem_univ,ite_true] using hs
  have h := log_average_bound p f hp h1
    (fun x hx => Finset.prod_pos fun d _ => hg x hx d) (by positivity) htotal
  rw [log_mul hc.ne' (by positivity)] at h
  refine le_trans (le_of_eq ?_) h
  simp only [residueKL_sample p _ o _ hp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases (hp x).eq_or_lt with h0|h0
  · simp [← h0]
  rw [← Finset.mul_sum, show log (f x) = ∑ d, log (g x d (a d x)) from
    log_prod (fun d _ => (hg x h0 d).ne')]

end SarnakK.PrimeTransfer
