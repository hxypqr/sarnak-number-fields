module

public import Mathlib

/-!
# Subtraction in the weighted change of length

Use the real inner product, taking the real part in the complex case.
`X` is the weighted sign √W X₀ and `D` multiplies by √W. The maps U and V
correspond to the two prime bands, and N multiplies by √νₖ. One choice of
the bands serves the entire finite list of enlarged test classes.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent
open Filter Topology

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

def score (X : E) (D : E →+ E) (A : E) : ℝ := inner ℝ X (D A)

def decrement (δ M : ℝ) : ℝ := δ ^ 2 / (32 * M)

/-- Data of one upper approximation. B represents B_*, C its conditional
model and C' the approximation by an upper test. Each error is measured
after rescaling the test to its actual cost. The hypotheses concern the
two bands and the model separately. -/
structure Upper (X : E) (D : E →+ E) (U V N : E → E)
    (A : E) (next : E → Prop) (ε : ℝ) where
  B : E
  C : E
  C' : E
  gram : |score X D A - score X D (U A)| ≤ ε
  remove : |‖D (U A)‖ ^ 2 - ‖U A‖ ^ 2| ≤ ε
  model : |‖C‖ ^ 2 - ‖U A‖ ^ 2| ≤ ε
  condition : |inner ℝ B C - ‖C‖ ^ 2| ≤ ε
  slice : inner ℝ A (U C') = inner ℝ B C'
  approxPair : |inner ℝ B C' - inner ℝ B C| ≤ ε
  approxNorm : |‖C'‖ ^ 2 - ‖C‖ ^ 2| ≤ ε
  label : |‖N C'‖ ^ 2 - ‖C'‖ ^ 2| ≤ ε
  jensen : ‖U C'‖ ^ 2 ≤ ‖N C'‖ ^ 2
  compare : |score X D (U C') - score X D (V C')| ≤ ε
  longer : |score X D (V C')| ≤ ε
  closed : next (A - U C')

variable {X A : E} {D : E →+ E} {U V N : E → E} {next : E → Prop} {δ M ε : ℝ}

/-- A deterministic estimate for the two approximation errors in `Upper`.
For N = √νₖ put β = B / √νₖ, extended by zero. The pointwise bound
|B| ≤ A₀ νₖ gives ‖β‖ ≤ A₀ √(∫νₖ). Only the difference word requires
a weighted estimate in this argument. -/
theorem approximation_errors {B C C' β : E} {L τ : ℝ}
    (hτ : 0 < τ) (hbudget : 2 * L * τ ≤ ε)
    (hβ : ‖β‖ ≤ L) (hsize : ‖C'‖ + ‖C‖ ≤ 2 * L)
    (hfactor : ∀ z, inner ℝ B z = inner ℝ β (N z))
    (happrox : ‖C' - C‖ ≤ τ)
    (hlabel : |‖N (C' - C)‖ ^ 2 - ‖C' - C‖ ^ 2| ≤ τ ^ 2) :
    |inner ℝ B C' - inner ℝ B C| ≤ ε ∧ |‖C'‖ ^ 2 - ‖C‖ ^ 2| ≤ ε := by
  have hN : ‖N (C' - C)‖ ≤ 2 * τ := by
    by_contra! h
    have hsq := pow_le_pow_left₀ (norm_nonneg _) happrox 2
    have hlarge := mul_self_lt_mul_self (by positivity : 0 ≤ 2 * τ) h
    linarith only [(abs_le.mp hlabel).2, hsq, hlarge, sq_nonneg τ]
  constructor
  · rw [← inner_sub_right, hfactor]
    refine (abs_real_inner_le_norm β _).trans ?_
    refine (mul_le_mul hβ hN (norm_nonneg _) ((norm_nonneg _).trans hβ)).trans ?_
    linarith only [hbudget]
  · rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg C') (norm_nonneg C))]
    have hd := (abs_norm_sub_norm_le C' C).trans happrox
    have hs := mul_le_mul hsize hd (abs_nonneg _)
      ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hsize)
    linarith only [hbudget, hs]

/-- The selected band retains enough unweighted energy by Cauchy–Schwarz. -/
theorem band_energy (hM : 0 < M) (hX : ‖X‖ ^ 2 ≤ M) (hδ : 0 < δ)
    (he : ε ≤ δ / 4) (ha : δ / 2 ≤ score X D A) (u : Upper X D U V N A next ε) :
    2 * decrement δ M ≤ ‖U A‖ ^ 2 + ε := by
  have hp : δ / 4 ≤ score X D (U A) := by
    linarith only [ha, he, (abs_le.mp u.gram).2]
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ δ / 4)
    (hp.trans (real_inner_le_norm X (D (U A)))) 2
  rw [mul_pow] at h
  have hc := h.trans (mul_le_mul hX (show ‖D (U A)‖ ^ 2 ≤ ‖U A‖ ^ 2 + ε by
    linarith only [(abs_le.mp u.remove).2]) (sq_nonneg _) hM.le)
  unfold decrement
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [hc]

/-- The energy drop follows from the upper model identities, while the
loss of weighted pairing uses only the comparison and the longer length. -/
theorem subtract (hM : 0 < M) (hX : ‖X‖ ^ 2 ≤ M) (hδ : 0 < δ)
    (he : ε ≤ δ / 4) (he' : 8 * ε ≤ decrement δ M)
    (ha : δ / 2 ≤ score X D A) (u : Upper X D U V N A next ε) :
    ∃ A', next A' ∧ score X D A - 2 * ε ≤ score X D A' ∧
      ‖A'‖ ^ 2 ≤ ‖A‖ ^ 2 - decrement δ M := by
  refine ⟨A - U u.C', u.closed, ?_, ?_⟩
  · have heq : score X D (A - U u.C') = score X D A - score X D (U u.C') := by
      simp only [score, map_sub, inner_sub_right]
    rw [heq]
    linarith only [(abs_le.mp u.compare).2, (abs_le.mp u.longer).2]
  · rw [norm_sub_sq_real, u.slice]
    linarith only [band_energy hM hX hδ he ha u, he', (abs_le.mp u.model).1,
      (abs_le.mp u.condition).1, (abs_le.mp u.approxPair).1,
      (abs_le.mp u.approxNorm).2, (abs_le.mp u.label).2, u.jensen]

/-- A large initial score would force negative squared norm in m steps.
The index on Test allows both cost and support to grow at each step. -/
theorem finite_bound {m : ℕ} {Test : ℕ → E → Prop}
    (hM : 0 < M) (hX : ‖X‖ ^ 2 ≤ M) (hδ : 0 < δ) (hε : 0 < ε)
    (hm : M < (m : ℝ) * decrement δ M) (he : ε ≤ δ / 4)
    (he' : 8 * ε ≤ decrement δ M) (hbudget : 8 * (m : ℝ) * ε ≤ δ)
    (hA : ‖A‖ ^ 2 ≤ M) (hstart : Test 0 A)
    (step : ∀ n < m, ∀ a, Test n a → δ / 2 ≤ score X D a →
      Nonempty (Upper X D U V N a (Test (n+1)) ε)) :
    score X D A < 3 * δ / 4 := by
  by_contra! hlarge
  have iterate (n : ℕ) (hn : n ≤ m) : ∃ a, Test n a ∧
      3 * δ / 4 - 2 * (n : ℝ) * ε ≤ score X D a ∧
      ‖a‖ ^ 2 ≤ M - (n : ℝ) * decrement δ M := by
    induction n with
    | zero => exact ⟨A, hstart, by simpa using hlarge, by simpa using hA⟩
    | succ n ih =>
      obtain ⟨a, ht, hp, hnrm⟩ := ih (by omega)
      have hnm : (n : ℝ) ≤ m := by exact_mod_cast (show n ≤ m by omega)
      have hkeep : δ / 2 ≤ score X D a := by
        linarith only [hp, hbudget, mul_le_mul_of_nonneg_right hnm hε.le]
      obtain ⟨u⟩ := step n hn a ht hkeep
      obtain ⟨b, hb, hp', hnrm'⟩ := subtract hM hX hδ he he' hkeep u
      refine ⟨b, hb, ?_, ?_⟩ <;> rw [Nat.cast_succ]
      · linarith only [hp, hp']
      · linarith only [hnrm, hnrm']
  obtain ⟨a, _, _, hnrm⟩ := iterate m le_rfl
  linarith only [hm, hnrm, sq_nonneg ‖a‖]

/-- Choose the iteration length and the error before passing to large
scales. The ambient space, weight and near maximizers may all vary. -/
theorem tendsto_zero {α : Type*} {l : Filter α} {F : α → Type*}
    [∀ i, SeminormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    (x : ∀ i, F i) (d : ∀ i, F i →+ F i) (base : ∀ i, F i → Prop) (b : α → ℝ)
    (hM : 0 < M) (hx : ∀ᶠ i in l, ‖x i‖ ^ 2 ≤ M)
    (hb : ∀ᶠ i in l, 0 ≤ b i)
    (pick : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, δ ≤ b i →
      ∃ A, base i A ∧ ‖A‖ ^ 2 ≤ M ∧ 3 * δ / 4 ≤ score (x i) (d i) A)
    (prepare : ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      ∃ (U V N : F i → F i) (Test : ℕ → F i → Prop),
        (∀ a, base i a → Test 0 a) ∧
        ∀ n < m, ∀ a, Test n a → δ / 2 ≤ score (x i) (d i) a →
          Nonempty (Upper (x i) (d i) U V N a (Test (n+1)) ε)) :
    Tendsto b l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hg : 0 < decrement δ M := by unfold decrement; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (M / decrement δ M)
  have hm' := (div_lt_iff₀ hg).mp hm
  let ε := min (δ / (8 * ((m : ℝ) + 1))) (decrement δ M / 8)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have h1 := (le_div_iff₀ (by positivity : 0 < 8 * ((m : ℝ) + 1))).mp
    (show ε ≤ δ / (8 * ((m : ℝ) + 1)) from min_le_left _ _)
  have h2 : 8 * ε ≤ decrement δ M := by
    linarith only [show ε ≤ decrement δ M / 8 from min_le_right _ _]
  have h3 : ε ≤ δ / 4 := by
    linarith only [h1, hε, mul_nonneg (Nat.cast_nonneg m) hε.le]
  have h4 : 8 * (m : ℝ) * ε ≤ δ := by linarith only [h1, hε]
  filter_upwards [hx, hb, pick δ hδ, prepare δ hδ m ε hε] with i hi hbi hp hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hbi]
  by_contra! h
  obtain ⟨a, ha, hnorm, hscore⟩ := hp h
  obtain ⟨U, V, N, Test, hbase, step⟩ := hr
  exact (finite_bound hM hi hδ hε hm' h3 h2 h4 hnorm (hbase a ha) step).not_ge hscore

end SarnakK.WeightedDescent
