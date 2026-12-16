module

public import SarnakK.LawEntropyBillAverage

/-!
# A random cell tuple followed by a uniform row

The second draw may have a different alphabet for every tuple.
Nothing in the earlier dictionary is selected again during these draws.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField
open scoped Classical BigOperators

variable {B : Type} [Fintype B] {D : B → Type} [∀ b, Fintype (D b)]

theorem sum_uniform_after (α : B → ℝ) (f : ∀ b, D b → ℝ) :
    ∑ x : (Σ b, D b), (α x.1 / Fintype.card (D x.1)) * f x.1 x.2 =
      ∑ b, α b * 𝔼 d, f b d := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp only
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_div,Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

variable {K L J : Type} [Field K] [NumberField K] [Fintype J] [Nonempty J]
    {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]
    {ρ : Measure (TimedOrbit K)} [IsFiniteMeasure ρ]
    [Fintype L] [DecidableEq L] {q : Ideal (𝓞 K)} [Fintype (𝓞 K ⧸ q)]
    {p : L → Ideal (𝓞 K)} [∀ j, Fintype (𝓞 K ⧸ p j)]

set_option maxHeartbeats 1600000 in
theorem TimedSamples.nested_extraError (h : TimedSamples e Ω R l ρ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) ρ ρ) (hρ : 0 < ρ.real Set.univ)
    (hq : q ≠ ⊥) (hn : ∀ j, p j ≠ ⊥) (hc : ∀ j, IsCoprime q (p j))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (W : (𝓞 K ⧸ q) → ℝ) (hw : ∀ b, 0 ≤ W b) (ht : (𝔼 b, W b) ≤ 1)
    (u : J → 𝓞 K) (g : TimedOrbit K → J → ℝ) (hg : Measurable g) (hb : ∀ y i, |g y i| ≤ 1)
    (α : B → ℝ) (F : ∀ b, D b → (∀ i, 𝓞 K ⧸ p i) → ℝ) (G : (∀ i, 𝓞 K ⧸ p i) → ℝ)
    {η c δ : ℝ} (hη : 0 ≤ η) (hc' : 0 ≤ c)
    (hG : ∀ z, ∑ b, α b * (𝔼 d, F b d z) ≤ c * G z)
    (hd : (𝔼 z, (G z - 1)^2) ≤ δ) :
    ∑ b, α b * (𝔼 d, η * extraError e ρ hq p hn W (F b d) u g) ≤
      η * (c * (wordError e ρ q hq W u g + 4 * Real.sqrt δ)) := by
  let a (x : Σ b, D b) := α x.1 / Fintype.card (D x.1)
  let f (x : Σ b, D b) := F x.1 x.2
  have hG' (z : ∀ i, 𝓞 K ⧸ p i) : ∑ x, a x * f x z ≤ c * G z :=
    (sum_uniform_after α (fun b d => F b d z)).le.trans (hG z)
  have he := h.average_extraError hs hρ hq hn hc hp W hw ht u g hg hb a f G hc' hG' hd
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he hη)
  rw [← sum_uniform_after α (fun b d => η * extraError e ρ hq p hn W (F b d) u g),Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end SarnakK.OrdinaryLaw
