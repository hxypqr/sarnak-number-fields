module

public import Mathlib

/-!
# Principal-ideal weights and the affine specialization

The specialization follows the unit-slope argument of Norm90732,
`sarnak-lean/proof/FromAffine.lean`. The variables here range over the
full ring of integers. We index the forms by an arbitrary finite set
so that the shifts themselves can serve as indices.
-/

@[expose] public section

namespace SarnakK

open Filter Topology UniqueFactorizationMonoid
open scoped Classical NumberField

inductive Weight
  | mobius
  | liouville

variable {K : Type} [Field K] [NumberField K]

/-- Factor the principal ideal, retaining all prime-ideal multiplicities. -/
noncomputable def principalFactors (x : 𝓞 K) : Multiset (Ideal (𝓞 K)) :=
  normalizedFactors (Ideal.span ({x} : Set (𝓞 K)))

/-- Both weights vanish at zero. Liouville uses the parity of the number of
prime factors with multiplicity. Möbius also kills repeated prime ideals. -/
noncomputable def weight (w : Weight) (x : 𝓞 K) : ℝ :=
  if x = 0 then 0
  else if w = .liouville ∨ (principalFactors x).Nodup then
    (-1 : ℝ) ^ (principalFactors x).card
  else 0

@[simp] theorem weight_zero (w : Weight) : weight w (0 : 𝓞 K) = 0 := by
  simp [weight]

@[simp] theorem weight_one (w : Weight) : weight w (1 : 𝓞 K) = 1 := by
  have h : principalFactors (1 : 𝓞 K) = 0 := by
    rw [principalFactors, Ideal.span_singleton_one, ← Ideal.one_eq_top, normalizedFactors_one]
  simp [weight, h]

theorem abs_weight_le_one (w : Weight) (x : 𝓞 K) : |weight w x| ≤ 1 := by
  unfold weight
  split_ifs <;> simp [abs_pow]

theorem liouville_mul (x y : 𝓞 K) :
    weight .liouville (x * y) = weight .liouville x * weight .liouville y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have hn (z : 𝓞 K) (hz : z ≠ 0) : Ideal.span ({z} : Set (𝓞 K)) ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
    exact hz
  have h : principalFactors (x * y) = principalFactors x + principalFactors y := by
    unfold principalFactors
    rw [← Ideal.span_singleton_mul_span_singleton, normalizedFactors_mul (hn x hx) (hn y hy)]
  simp [weight, hx, hy, mul_ne_zero hx hy, h, pow_add]

/-- Invariance under the subgroup d𝓞 for one positive rational integer d. -/
def PeriodicWeight (c : 𝓞 K → ℂ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ n z : 𝓞 K, c (n + (d : 𝓞 K) * z) = c n

/-- Ordinary affine cancellation on the windows A with normalizer W.
For a degree D number field the intended normalizer is R ↦ R ^ D.
This is the arithmetic input, i.e. the conclusion of Theorem 1.2. -/
def AffineChowla (A : ℝ → Finset (𝓞 K)) (W : ℝ → ℝ) : Prop :=
  ∀ {ι : Type} (s : Finset ι), s.Nonempty →
    ∀ (a b : ι → 𝓞 K), (∀ i ∈ s, a i ≠ 0) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * b j ≠ a j * b i) →
    ∀ c : 𝓞 K → ℂ, PeriodicWeight c → ∀ w : ι → Weight,
      Tendsto (fun R : ℝ =>
        (∑ n ∈ A R, c n * ((∏ i ∈ s, weight (w i) (a i * n + b i) : ℝ) : ℂ)) /
          (W R : ℂ)) atTop (𝓝 0)

variable {A : ℝ → Finset (𝓞 K)} {W : ℝ → ℝ}

/-- Unit slopes, distinct shifts, constant multiplier and a common weight. -/
theorem AffineChowla.shift_correlations (h : AffineChowla A W) (w : Weight)
    (s : Finset (𝓞 K)) (hs : s.Nonempty) :
    Tendsto (fun R : ℝ => (∑ n ∈ A R, ∏ i ∈ s, weight w (n + i)) / W R) atTop (𝓝 0) := by
  have hc : PeriodicWeight (fun _ : 𝓞 K => (1 : ℂ)) := ⟨1, Nat.one_pos, fun _ _ => rfl⟩
  have ht := h s hs (fun _ => 1) (fun i => i) (fun _ _ => one_ne_zero)
    (fun i _ j _ hij => by simpa only [one_mul] using hij.symm)
    (fun _ => 1) hc (fun _ => w)
  simpa only [Function.comp_def, one_mul, Complex.div_ofReal_re, Complex.re_sum,
    Complex.ofReal_re, Complex.zero_re] using (Complex.continuous_re.tendsto 0).comp ht

/-- Only the nonempty even subfamily is used by the symmetric product estimate. -/
theorem AffineChowla.even_correlations (h : AffineChowla A W) (w : Weight) :
    ∀ s : Finset (𝓞 K), s.Nonempty → Even s.card →
      Tendsto (fun R : ℝ => (∑ n ∈ A R, ∏ i ∈ s, weight w (n + i)) / W R)
        atTop (𝓝 0) :=
  fun s hs _ => h.shift_correlations w s hs

end SarnakK
