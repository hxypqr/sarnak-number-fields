module

public import SarnakK.LabelledWalks
public import SarnakK.BipartitePrune

/-!
# Coverage in a simultaneous lift

First take four strong steps. The uniform four-step estimate rules out
an exceptional set of mass σ. To pass from U to W use the majorant on
a rectangle of exceptional vertices. Subsequent steps need only the
column bound. Each estimate uses the original vertex measure.

The first weak step uses ε(μ(A)+μ(B))/2, the arithmetic-mean bound for
the square-root term in the manuscript. The resulting εσ loss can be
kept together with the deleted edge mass.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V : Type}

/-- Weak propagation includes points already reached. For a symmetric
kernel one may use edges in either direction. -/
def spread (K : V → V → ℝ) (P : V → Prop) (x : V) : Prop :=
  P x ∨ ∃ y, P y ∧ 0 < K x y

def missed (A : Finset V) (P : V → Prop) : Finset V :=
  A.filter fun x => ¬ P x

/-- The error bound after n more weak steps at degree floor t. -/
def weakLoss (t e u : ℝ) : ℕ → ℝ
  | 0 => u
  | n + 1 => (e + weakLoss t e u n) / t

variable [Fintype V]

/-- Polarization controls the sum of the two orientations even when
the error kernel is not symmetric. -/
theorem polarized_error {m ε : ℝ} (E : V → V → ℝ)
    (hE : ∀ f : V → ℝ, |m * ∑ x, f x * step m E f x| ≤ ε * (m * ∑ x, f x ^ 2))
    (f g : V → ℝ) :
    (m * ∑ x, f x * step m E g x) + (m * ∑ x, g x * step m E f x) ≤
      ε * ((m * ∑ x, f x ^ 2) + (m * ∑ x, g x ^ 2)) := by
  have hp (x : V) : step m E (fun y => f y + g y) x =
      step m E f x + step m E g x := by
    simp only [step, mul_add, Finset.sum_add_distrib]
  have hn (x : V) : step m E (fun y => f y - g y) x =
      step m E f x - step m E g x := by
    simp only [step, mul_sub, Finset.sum_sub_distrib]
  have h₁ := (abs_le.mp (hE (fun x => f x + g x))).2
  have h₂ := (abs_le.mp (hE (fun x => f x - g x))).1
  simp only [hp, hn, sq, add_mul, sub_mul, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib] at h₁ h₂ ⊢
  linarith only [h₁, h₂]

theorem biMass_majorant {m C ε : ℝ} (hm : 0 ≤ m) (T E : V → V → ℝ)
    (hs : ∀ x y, T x y = T y x) (hdom : ∀ x y, T x y ≤ C + E x y)
    (hE : ∀ f : V → ℝ, |m * ∑ x, f x * step m E f x| ≤ ε * (m * ∑ x, f x ^ 2))
    (A B : Finset V) :
    biMass m T A B ≤ C * mass m A * mass m B + ε / 2 * (mass m A + mass m B) := by
  have h (U W : Finset V) : biMass m T U W ≤
      C * mass m U * mass m W + biMass m E U W := by
    calc
      _ ≤ biMass m (fun x y => C + E x y) U W :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hdom x y) hm) hm
      _ = _ := by
        simp only [biMass, mass, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
        ring
  have hi (U W : Finset V) :
      (m * ∑ x, ind U x * step m E (ind W) x) = biMass m E U W := by
    simp [ind, step, biMass, ite_mul, mul_ite]
  have hsq (U : Finset V) : (m * ∑ x, ind U x ^ 2) = mass m U := by
    have hh (x : V) : ind U x ^ 2 = ind U x := by unfold ind; split <;> simp
    simp only [hh]
    simp [ind, mass]
  have he := polarized_error E hE (ind A) (ind B)
  rw [hi, hi, hsq, hsq] at he
  have h' := h B A
  rw [biMass_symm m hs B A] at h'
  linarith only [h A B, h', he]

/-- Every incoming edge to an unreached target either was deleted or
leads back into the unreached part of the previous layer. -/
theorem missed_charge {m t e : ℝ} (hm : 0 ≤ m) (T K : V → V → ℝ)
    (hle : ∀ x y, K x y ≤ T x y)
    (hl : (m * ∑ x, m * ∑ y, (T x y - K x y)) ≤ e)
    (A B : Finset V) (hdeg : ∀ x ∈ B, t ≤ m * ∑ y ∈ A, T x y)
    (P : V → Prop) :
    t * mass m (missed B (spread K P)) ≤
      e + biMass m T (missed B (spread K P)) (missed A P) := by
  let R := missed B (spread K P)
  have hr (x : V) (hx : x ∈ R) :
      t ≤ (m * ∑ y, (T x y - K x y)) + (m * ∑ y ∈ missed A P, T x y) := by
    obtain ⟨hxB, hxP⟩ := Finset.mem_filter.mp hx
    refine (hdeg x hxB).trans ?_
    have hu : (m * ∑ y ∈ A, (T x y - K x y)) ≤ m * ∑ y, (T x y - K x y) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ A) (fun y _ _ => sub_nonneg.mpr (hle x y))) hm
    refine le_trans ?_ (add_le_add hu le_rfl)
    rw [missed, Finset.sum_filter, ← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) hm
    by_cases hy : P y
    · have hxy : K x y ≤ 0 := le_of_not_gt fun h => hxP (Or.inr ⟨y, hy, h⟩)
      rw [ite_eq_right (not_not.mpr hy)]
      linarith only [hxy]
    · rw [ite_eq_left hy]
      linarith only [hle x y]
  have he : (m * ∑ x ∈ R, m * ∑ y, (T x y - K x y)) ≤ e :=
    le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ R) (fun x _ _ => mul_nonneg hm
        (Finset.sum_nonneg fun y _ => sub_nonneg.mpr (hle x y)))) hm) hl
  have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hr) hm
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, mul_add] at h
  change t * (m * (R.card : ℝ)) ≤ e + (m * ∑ x ∈ R, m * ∑ y ∈ missed A P, T x y)
  linarith only [h, he]

/-- First weak step. Absorb the contribution from a source exception
of mass at most σ into the target degree, with no division by σ. -/
theorem weak_first {m t e C ε σ : ℝ} (hm : 0 ≤ m)
    (hc : 0 ≤ C) (he : 0 ≤ ε) (hsmall : 2 * C * σ + ε ≤ t)
    (T K E : V → V → ℝ) (hs : ∀ x y, T x y = T y x)
    (hle : ∀ x y, K x y ≤ T x y)
    (hl : (m * ∑ x, m * ∑ y, (T x y - K x y)) ≤ e)
    (hdom : ∀ x y, T x y ≤ C + E x y)
    (hE : ∀ f : V → ℝ, |m * ∑ x, f x * step m E f x| ≤ ε * (m * ∑ x, f x ^ 2))
    (A B : Finset V) (hdeg : ∀ x ∈ B, t ≤ m * ∑ y ∈ A, T x y)
    (P : V → Prop) (hP : mass m (missed A P) ≤ σ) :
    t * mass m (missed B (spread K P)) ≤ 2 * e + ε * σ := by
  let R := missed B (spread K P)
  have hr : 0 ≤ mass m R := mul_nonneg hm (Nat.cast_nonneg _)
  have h := (missed_charge hm T K hle hl A B hdeg P).trans
    (add_le_add le_rfl (biMass_majorant hm T E hs hdom hE R (missed A P)))
  change t * mass m R ≤ _
  linarith only [h, mul_le_mul_of_nonneg_left hP (mul_nonneg hc hr),
    mul_le_mul_of_nonneg_left hP he, mul_le_mul_of_nonneg_right hsmall hr]

/-- Subsequent weak steps use only the column bound. -/
theorem weak_next {m t e : ℝ} (hm : 0 ≤ m) (T K : V → V → ℝ)
    (hp : ∀ x y, 0 ≤ T x y) (hs : ∀ x y, T x y = T y x)
    (h1 : ∀ x, (m * ∑ y, T x y) ≤ 1) (hle : ∀ x y, K x y ≤ T x y)
    (hl : (m * ∑ x, m * ∑ y, (T x y - K x y)) ≤ e)
    (A B : Finset V) (hdeg : ∀ x ∈ B, t ≤ m * ∑ y ∈ A, T x y)
    (P : V → Prop) :
    t * mass m (missed B (spread K P)) ≤ e + mass m (missed A P) := by
  refine (missed_charge hm T K hle hl A B hdeg P).trans (add_le_add le_rfl ?_)
  rw [biMass_symm m hs]
  exact biMass_le hm T hp h1 _ _

/-- Two weak steps cover both sides of the pruned bipartite graph.
Points already reached on the first step remain available. -/
theorem weak_pair {m t e C ε σ : ℝ} (hm : 0 ≤ m) (ht : 0 < t)
    (hc : 0 ≤ C) (he : 0 ≤ ε) (hsmall : 2 * C * σ + ε ≤ t)
    (T K E : V → V → ℝ) (hp : ∀ x y, 0 ≤ T x y) (hs : ∀ x y, T x y = T y x)
    (h1 : ∀ x, (m * ∑ y, T x y) ≤ 1) (hle : ∀ x y, K x y ≤ T x y)
    (hl : (m * ∑ x, m * ∑ y, (T x y - K x y)) ≤ e)
    (hdom : ∀ x y, T x y ≤ C + E x y)
    (hE : ∀ f : V → ℝ, |m * ∑ x, f x * step m E f x| ≤ ε * (m * ∑ x, f x ^ 2))
    (A B : Finset V) (ha : ∀ x ∈ A, t ≤ m * ∑ y ∈ B, T x y)
    (hb : ∀ x ∈ B, t ≤ m * ∑ y ∈ A, T x y)
    (P : V → Prop) (hP : mass m (missed A P) ≤ σ) :
    mass m (missed (A ∪ B) (spread K (spread K P))) ≤
      (e + (2 * e + ε * σ) / t) / t + (2 * e + ε * σ) / t := by
  let Q := spread K P
  have hB : mass m (missed B Q) ≤ (2 * e + ε * σ) / t := by
    rw [le_div_iff₀ ht, mul_comm]
    exact weak_first hm hc he hsmall T K E hs hle hl hdom hE A B hb P hP
  have hA : mass m (missed A (spread K Q)) ≤ (e + (2 * e + ε * σ) / t) / t := by
    rw [le_div_iff₀ ht, mul_comm]
    exact (weak_next hm T K hp hs h1 hle hl B A ha Q).trans (add_le_add le_rfl hB)
  have hsub : missed (A ∪ B) (spread K Q) ⊆ missed A (spread K Q) ∪ missed B Q := by
    intro x hx
    obtain ⟨hAB, hxQ⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_union.mpr
    rcases Finset.mem_union.mp hAB with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨h, hxQ⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨h, fun h' => hxQ (Or.inl h')⟩)
  refine le_trans ?_ (add_le_add hA hB)
  unfold mass
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hm
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem weak_chain {m t e u : ℝ} (hm : 0 ≤ m) (ht : 0 < t) (T K : V → V → ℝ)
    (hp : ∀ x y, 0 ≤ T x y) (hs : ∀ x y, T x y = T y x)
    (h1 : ∀ x, (m * ∑ y, T x y) ≤ 1) (hle : ∀ x y, K x y ≤ T x y)
    (hl : (m * ∑ x, m * ∑ y, (T x y - K x y)) ≤ e)
    (U : ℕ → Finset V) (P : V → Prop) (hP : mass m (missed (U 0) P) ≤ u)
    (n : ℕ) (hd : ∀ i < n, ∀ x ∈ U (i + 1), t ≤ m * ∑ y ∈ U i, T x y) :
    mass m (missed (U n) ((spread K)^[n] P)) ≤ weakLoss t e u n := by
  induction n with
  | zero => exact hP
  | succ n ih =>
    rw [Function.iterate_succ_apply', weakLoss, le_div_iff₀ ht, mul_comm]
    exact (weak_next hm T K hp hs h1 hle hl (U n) (U (n + 1))
      (hd n (Nat.lt_succ_self n)) ((spread K)^[n] P)).trans
      (add_le_add le_rfl (ih fun i hi => hd i (Nat.lt_succ_of_lt hi)))

/-- Four strong steps from A, two weak steps across U and W, then four
weak steps along the successive layers. Here m is kept explicit to make
the hypotheses compatible with the pruning estimates. -/
theorem lift_coverage {m L N β σ t r e C ε : ℝ}
    (hL : 0 < L) (hN : 0 < N) (hm : m = 1 / L)
    (ht : 0 < t) (hr : 0 < r) (hc : 0 ≤ C) (he : 0 ≤ ε)
    (hsmall : 2 * C * σ + ε ≤ t)
    (T K E : V → V → ℝ) (hp : ∀ x y, 0 ≤ T x y) (hs : ∀ x y, T x y = T y x)
    (h1 : ∀ x, (m * ∑ y, T x y) ≤ 1) (hle : ∀ x y, K x y ≤ T x y)
    (hl : (m * ∑ x, m * ∑ y, (T x y - K x y)) ≤ e)
    (hdom : ∀ x y, T x y ≤ C + E x y)
    (hE : ∀ f : V → ℝ, |m * ∑ x, f x * step m E f x| ≤ ε * (m * ∑ x, f x ^ 2))
    (c : V → V → ℕ) (hsub : ∀ x y, walkKernel L N c x y ≤ T x y)
    (hstrong : 4 * (m * ∑ x, m * ∑ y, (T x y - walkKernel L N c x y)) < β)
    (A U W : Finset V)
    (hpaths : ∀ B ⊆ U, σ ≤ mass m B → β ≤ m * ∑ x ∈ A, step m T (step m T (two m T B)) x)
    (hu : ∀ x ∈ U, t ≤ m * ∑ y ∈ W, T x y)
    (hw : ∀ x ∈ W, t ≤ m * ∑ y ∈ U, T x y)
    (D : ℕ → Finset V) (h0 : D 0 = U ∪ W)
    (hd : ∀ i < 4, ∀ x ∈ D (i + 1), r ≤ m * ∑ y ∈ D i, T x y) :
    mass m (missed (D 4) ((spread K)^[6] (reached c A 4))) ≤
      weakLoss r e ((e + (2 * e + ε * σ) / t) / t + (2 * e + ε * σ) / t) 4 := by
  subst m
  have hpos : 0 ≤ 1 / L := by positivity
  have hK (x y : V) : 0 ≤ walkKernel L N c x y := by unfold walkKernel; positivity
  have hA : mass (1 / L) (missed U (reached c A 4)) < σ := by
    refine four_walk_coverage hL hN (sub_pos.mpr hstrong) c A U ?_
    intro B hB hb
    linarith only [hpaths B hB hb, four_step_loss hpos T (walkKernel L N c) hs hK hsub h1 A B]
  have hpair := weak_pair hpos ht hc he hsmall T K E hp hs h1 hle hl hdom hE U W hu hw
    (reached c A 4) hA.le
  rw [← h0] at hpair
  exact weak_chain hpos hr T K hp hs h1 hle hl D (spread K (spread K (reached c A 4)))
    hpair 4 hd

end SarnakK.RobustSet
