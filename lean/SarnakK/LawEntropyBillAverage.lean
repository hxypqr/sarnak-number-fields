module

public import SarnakK.LawEntropyBill
public import SarnakK.LawEntropyRecovery

/-!
# Removing additional factors after averaging over rows

The mixture of auxiliary factors only needs an upper bound. In the
prime test this permits restoring the deleted prime after dividing.
The prediction error inside the integral need not be independent
of any of these residue classes.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

variable {X J A B Z : Type} [MeasurableSpace X]
    [Fintype J] [Nonempty J] [Fintype A] [Fintype B] [Fintype Z] [Nonempty Z]

theorem dominated_mixture (μ : Measure X) (u : X → B) (z : X → Z)
    (hj : ∀ f : B → Z → ℝ, Integrable (fun y => f (u y) (z y)) μ ∧
      (∫ y, f (u y) (z y) ∂μ) = 𝔼 b, 𝔼 x, f b x)
    (w : J → B → ℝ) (hw : ∀ i b, 0 ≤ w i b) (ht : ∀ i, (𝔼 b, w i b) ≤ 1)
    (α : A → ℝ) (g : J → A → Z → ℝ) (G : J → Z → ℝ) {c δ : ℝ} (hc : 0 ≤ c)
    (hG : ∀ i x, ∑ a, α a * g i a x ≤ c * G i x)
    (hd : ∀ i, (𝔼 x, (G i x - 1)^2) ≤ δ)
    (F : J → X → ℝ) (hf : ∀ i, AEStronglyMeasurable (F i) μ)
    (hn : ∀ i y, 0 ≤ F i y) (hb : ∀ i, ∀ᵐ y ∂μ, |F i y| ≤ 4) :
    ∑ a, α a * (∫ y, 𝔼 i, w i (u y) * g i a (z y) * F i y ∂μ) ≤
      c * ((∫ y, 𝔼 i, w i (u y) * F i y ∂μ) + 4 * Real.sqrt δ) := by
  have h (i : J) := replace_public_loss μ u z hj (w i) (hw i) (ht i) (G i)
    (hd i) (F i) (hf i) (hb i)
  let H (a : A) (y : X) := 𝔼 i, w i (u y) * g i a (z y) * F i y
  have hi (a : A) : Integrable (H a) μ := integrable_rows _ (fun i =>
    (replace_public_loss μ u z hj (w i) (hw i) (ht i) (g i a)
      le_rfl (F i) (hf i) (hb i)).1)
  have he (y : X) : ∑ a, α a * H a y ≤
      c * (𝔼 i, w i (u y) * G i (z y) * F i y) := by
    simp only [H,Finset.mul_expect,← Finset.expect_sum_comm]
    refine Finset.expect_le_expect (fun i _ => ?_)
    refine le_trans (le_of_eq ?_) (le_trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG i (z y)) (hw i (u y)))
        (hn i y)) (le_of_eq ?_))
    · simp only [Finset.mul_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      ring
    · ring
  change ∑ a, α a * (∫ y, H a y ∂μ) ≤ _
  simp only [← integral_const_mul]
  have hi' (a : A) (_ : a ∈ Finset.univ) := (hi a).const_mul (α a)
  rw [← integral_finsetSum _ (f := fun a y => α a * H a y) hi']
  refine (integral_mono (integrable_finsetSum _ hi')
    ((integrable_rows _ (fun i => (h i).1)).const_mul c) he).trans ?_
  rw [integral_const_mul,integral_rows _ (fun i => (h i).1),
    integral_rows _ (fun i => (h i).2.1)]
  refine mul_le_mul_of_nonneg_left ?_ hc
  refine (Finset.expect_le_expect (s := Finset.univ) (fun i _ =>
    sub_le_iff_le_add'.mp (abs_le.mp (h i).2.2).2)).trans_eq ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const]

variable {K L : Type} [Field K] [NumberField K]
    {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]
    {ρ : Measure (TimedOrbit K)} [IsFiniteMeasure ρ]
    [Fintype L] [DecidableEq L] {q : Ideal (𝓞 K)} [Fintype (𝓞 K ⧸ q)]
    {p : L → Ideal (𝓞 K)} [∀ j, Fintype (𝓞 K ⧸ p j)]
local notation "Y" => TimedOrbit K

set_option maxHeartbeats 2000000 in
theorem TimedSamples.average_extraError (h : TimedSamples e Ω R l ρ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) ρ ρ) (hρ : 0 < ρ.real Set.univ)
    (hq : q ≠ ⊥) (hn : ∀ j, p j ≠ ⊥) (hc : ∀ j, IsCoprime q (p j))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (W : (𝓞 K ⧸ q) → ℝ) (hw : ∀ b, 0 ≤ W b) (ht : (𝔼 b, W b) ≤ 1)
    (u : J → 𝓞 K) (g : Y → J → ℝ) (hg : Measurable g) (hb : ∀ y i, |g y i| ≤ 1)
    (α : A → ℝ) (F : A → (∀ i, 𝓞 K ⧸ p i) → ℝ) (G : (∀ i, 𝓞 K ⧸ p i) → ℝ)
    {c δ : ℝ} (hc' : 0 ≤ c) (hG : ∀ z, ∑ a, α a * F a z ≤ c * G z)
    (hd : (𝔼 z, (G z - 1)^2) ≤ δ) :
    ∑ a, α a * extraError e ρ hq p hn W (F a) u g ≤
      c * (wordError e ρ q hq W u g + 4 * Real.sqrt δ) := by
  let w (i : J) (b : 𝓞 K ⧸ q) := W (b + Ideal.Quotient.mk q (u i))
  let t (i : J) (j : L) := Ideal.Quotient.mk (p j) (u i)
  have ht' (i : J) : (𝔼 b, w i b) ≤ 1 :=
    le_trans (le_of_eq (Fintype.expect_equiv (Equiv.addRight (Ideal.Quotient.mk q (u i)))
      (w i) W (fun _ => rfl))) ht
  refine dominated_mixture (unitMass ρ) (fun y : Y => readIdeal e q hq y.2)
    (readRows e p hn) (h.unit_crt hs hρ hq hn hc hp) w (fun _ _ => hw _) ht'
    α (fun i a z => F a (z + t i)) (fun i z => G (z + t i)) hc'
    (fun _ _ => hG _) ?_ (fun i y => (prediction ρ (u i : K) y - g y i)^2) ?_
    (fun _ _ => sq_nonneg _) ?_
  · intro i
    exact le_trans (le_of_eq (Fintype.expect_equiv (Equiv.addRight (t i)) _ _
      (fun _ => rfl))) hd
  · exact fun i => (((prediction_measurable ρ (u i : K)).sub
      ((measurable_pi_apply i).comp hg)).pow_const 2).aestronglyMeasurable
  intro i
  filter_upwards [unitMass_ae (prediction_bound ρ (u i : K))] with y hy
  have hle : |prediction ρ (u i : K) y - g y i| ≤ 2 :=
    (abs_sub _ _).trans (by linarith only [hy,hb y i])
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) hle 2).trans (by norm_num)

end SarnakK.OrdinaryLaw
