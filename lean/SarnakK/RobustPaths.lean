module

public import SarnakK.RobustSet

/-!
# Four-step paths from the rectangle comparison

The finite vertex measure gives each point mass m. Neither the matrix
nor its square needs to be a stochastic matrix. Positivity and symmetry
suffice for the last passage from two to four steps.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V : Type} [Fintype V]

def step (m : ℝ) (T : V → V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  m * ∑ y, T x y * f y

def ind (S : Finset V) (x : V) : ℝ := if x ∈ S then 1 else 0

def two (m : ℝ) (T : V → V → ℝ) (S : Finset V) :=
  step m T (step m T (ind S))

theorem adjoint (m : ℝ) {T : V → V → ℝ} (hsym : ∀ x y, T x y = T y x)
    (f g : V → ℝ) :
    (∑ x, f x * step m T g x) = ∑ x, step m T f x * g x := by
  simp only [step, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hsym y x]
  ring

theorem four_identity (m : ℝ) {T : V → V → ℝ} (hsym : ∀ x y, T x y = T y x)
    (S S' : Finset V) :
    m * (∑ x ∈ S, step m T (step m T (two m T S')) x) =
    m * ∑ x, two m T S x * two m T S' x := by
  have he (g : V → ℝ) : (∑ x ∈ S, g x) = ∑ x, ind S x * g x := by
    simp [ind, ite_mul, ← Finset.sum_filter]
  rw [he, adjoint m hsym]
  exact congrArg (m * ·) (adjoint m hsym (step m T (ind S)) (two m T S'))

theorem two_nonneg {m : ℝ} (hm : 0 ≤ m) {T : V → V → ℝ}
    (hT : ∀ x y, 0 ≤ T x y) (S : Finset V) (w : V) : 0 ≤ two m T S w := by
  have h (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) (x : V) : 0 ≤ step m T f x :=
    mul_nonneg hm (Finset.sum_nonneg fun y _ => mul_nonneg (hT x y) (hf y))
  exact h _ (h (ind S) (fun x => by unfold ind; split <;> norm_num)) w

/-- Cauchy–Schwarz on a measure of total mass at most one. -/
theorem min_square {m : ℝ} (hm : 0 ≤ m) (hcap : m * Fintype.card V ≤ 1)
    (f g : V → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    (m * ∑ w, min (f w) (g w)) ^ 2 ≤ m * ∑ w, f w * g w := by
  let a (w : V) := min (f w) (g w)
  have hc : (∑ w, a w) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ w, a w ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : V => (1 : ℝ)) a
  calc
    _ ≤ m ^ 2 * ((Fintype.card V : ℝ) * ∑ w, a w ^ 2) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = (m * Fintype.card V) * (m * ∑ w, a w ^ 2) := by ring
    _ ≤ m * ∑ w, a w ^ 2 := mul_le_of_le_one_left
      (mul_nonneg hm (Finset.sum_nonneg fun w _ => sq_nonneg _)) hcap
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) hm
      rw [sq]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (hf w) (hg w)) (hf w)

/-- Use different rectangles on the two sides of the crossing set.
This is where the two rectangle errors are spent. -/
theorem min_transfer {m h ε : ℝ} (hm : 0 ≤ m) (hh : 0 ≤ h)
    (a b f g : V → ℝ) (ha : ∀ w, 0 ≤ a w ∧ a w ≤ 1) (hb : ∀ w, 0 ≤ b w ∧ b w ≤ 1)
    (hleft : ∀ Z : Finset V, h * (m * ∑ w ∈ Z, a w) ≤ m * (∑ w ∈ Z, f w) + ε)
    (hright : ∀ Z : Finset V, h * (m * ∑ w ∈ Z, b w) ≤ m * (∑ w ∈ Z, g w) + ε) :
    h * (m * ∑ w, a w * b w) - 2 * ε ≤ m * ∑ w, min (f w) (g w) := by
  let p (w : V) := f w ≤ g w
  let Z := Finset.univ.filter p
  let Z' := Finset.univ.filter fun w => ¬ p w
  have hl : h * (m * ∑ w ∈ Z, a w * b w) ≤ m * (∑ w ∈ Z, min (f w) (g w)) + ε := by
    have he : (∑ w ∈ Z, min (f w) (g w)) = ∑ w ∈ Z, f w :=
      Finset.sum_congr rfl fun w hw => min_eq_left (Finset.mem_filter.mp hw).2
    rw [he]
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun w _ => mul_le_of_le_one_right (ha w).1 (hb w).2) hm) hh) (hleft Z)
  have hr : h * (m * ∑ w ∈ Z', a w * b w) ≤ m * (∑ w ∈ Z', min (f w) (g w)) + ε := by
    have he : (∑ w ∈ Z', min (f w) (g w)) = ∑ w ∈ Z', g w :=
      Finset.sum_congr rfl fun w hw => min_eq_right (le_of_not_ge (Finset.mem_filter.mp hw).2)
    rw [he]
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun w _ => mul_le_of_le_one_left (hb w).1 (ha w).2) hm) hh) (hright Z')
  have split_sum (u : V → ℝ) : (∑ w, u w) = (∑ w ∈ Z, u w) + ∑ w ∈ Z', u w :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ p u).symm
  rw [split_sum (fun w => a w * b w), split_sum (fun w => min (f w) (g w))]
  linarith only [hl,hr]

/-- Uniformly for all large subsets of the selected set. The lower
bound is positive whenever the comparison error is sufficiently small. -/
theorem four_paths {m κ σ h ε : ℝ} (hm : 0 ≤ m) (hcap : m * Fintype.card V ≤ 1)
    (hκ : 0 < κ) (hσ : 0 < σ) (hh : 0 ≤ h)
    (T : V → V → ℝ) (hT : ∀ x y, 0 ≤ T x y) (hsym : ∀ x y, T x y = T y x)
    (U : V → Finset V) (hdense : 4 * κ ≤ m * ∑ z, mass m (U z))
    (hrect : ∀ S Z : Finset V, h * (m * ∑ w ∈ Z, mass m (S ∩ U w)) ≤
      m * (∑ w ∈ Z, two m T S w) + ε) :
    ∃ A : Finset V, κ ≤ mass m A ∧ ∀ S ⊆ A, ∀ S' ⊆ A,
      σ ≤ mass m S → σ ≤ mass m S' →
      (max 0 (h * ((κ * σ ^ 2 / 100) * σ ^ 2 / 2) - 2 * ε)) ^ 2 ≤
        m * ∑ x ∈ S, step m T (step m T (two m T S')) x := by
  obtain ⟨z,hz,he⟩ := select_neighbourhood m U hm hcap hκ hσ hdense
  refine ⟨U z,hz,?_⟩
  intro S hs S' hs' hS hS'
  have hl := common_lower m U (v := κ * σ ^ 2 / 100) hm hσ.le (by positivity) he hs hs' hS hS'
  have hmass (B : Finset V) : 0 ≤ mass m B ∧ mass m B ≤ 1 :=
    ⟨mul_nonneg hm (Nat.cast_nonneg _),
     (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_univ B)) hm).trans hcap⟩
  have hmin := min_transfer hm hh (fun w => mass m (S ∩ U w))
    (fun w => mass m (S' ∩ U w)) (two m T S) (two m T S')
    (fun _ => hmass _) (fun _ => hmass _) (hrect S) (hrect S')
  rw [four_identity m hsym]
  refine le_trans ?_ (min_square hm hcap _ _ (two_nonneg hm hT S) (two_nonneg hm hT S'))
  refine pow_le_pow_left₀ (le_max_left _ _) (max_le ?_ ?_) 2
  · exact mul_nonneg hm (Finset.sum_nonneg fun w _ =>
      le_min (two_nonneg hm hT S w) (two_nonneg hm hT S' w))
  · exact (sub_le_sub (mul_le_mul_of_nonneg_left hl hh) le_rfl).trans hmin

end SarnakK.RobustSet
