module

public import SarnakK.LawEntropyBillAverage

/-!
# Averaging row losses with varying residue labels

Each row may name only some of the public labels. The inclusion can
repeat labels and can even use a finer modulus in the common family.
Only that common family has to satisfy the CRT independence conditions.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

variable {K J M : Type} [Field K] [NumberField K] [Fintype J]
    {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {ρ : Measure (TimedOrbit K)} [IsFiniteMeasure ρ]
    {q : Ideal (𝓞 K)} {p : M → Ideal (𝓞 K)}
local notation "Y" => TimedOrbit K

def reindexExtra {L : Type} (p : M → Ideal (𝓞 K)) (r : L → Ideal (𝓞 K))
    (ι : L → M) (hι : ∀ i, p (ι i) ≤ r i) (F : (∀ i, 𝓞 K ⧸ r i) → ℝ)
    (z : ∀ j, 𝓞 K ⧸ p j) : ℝ :=
  F (fun i => Ideal.Quotient.factor (hι i) (z (ι i)))

theorem TimedSamples.extraError_reindex (h : TimedSamples e Ω R l ρ)
    (hq : q ≠ ⊥) (hn : ∀ j, p j ≠ ⊥)
    {L : Type} [Fintype L] {r : L → Ideal (𝓞 K)} (hr : ∀ i, r i ≠ ⊥)
    (ι : L → M) (hι : ∀ i, p (ι i) ≤ r i)
    (W : (𝓞 K ⧸ q) → ℝ) (F : (∀ i, 𝓞 K ⧸ r i) → ℝ)
    (u : J → 𝓞 K) (g : Y → J → ℝ) :
    extraError e ρ hq r hr W F u g =
      extraError e ρ hq p hn W (reindexExtra p r ι hι F) u g := by
  refine integral_congr_ae ?_
  apply unitMass_ae
  filter_upwards [ae_all_iff.mpr (fun i => h.readIdeal_factor (hn (ι i)) (hr i) (hι i))]
    with y hy
  refine Finset.expect_congr rfl fun i _ => ?_
  simp only [extraAt,reindexExtra,readRows,map_add,Ideal.Quotient.factor_mk,hy]

variable [Nonempty J] [Fintype M] [DecidableEq M]
    [Fintype (𝓞 K ⧸ q)] [∀ j, Fintype (𝓞 K ⧸ p j)]
    {A : Type} [Fintype A] {L : A → Type} [∀ a, Fintype (L a)]

set_option maxHeartbeats 1800000 in
theorem TimedSamples.row_bills (h : TimedSamples e Ω R l ρ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) ρ ρ) (hρ : 0 < ρ.real Set.univ)
    (hq : q ≠ ⊥) (hn : ∀ j, p j ≠ ⊥) (hc : ∀ j, IsCoprime q (p j))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (W : (𝓞 K ⧸ q) → ℝ) (hw : ∀ b, 0 ≤ W b) (ht : (𝔼 b, W b) ≤ 1)
    (u : J → 𝓞 K) (g : Y → J → ℝ) (hg : Measurable g) (hb : ∀ y i, |g y i| ≤ 1)
    (r : ∀ a, L a → Ideal (𝓞 K)) (hr : ∀ a i, r a i ≠ ⊥)
    (ι : ∀ a, L a → M) (hι : ∀ a i, p (ι a i) ≤ r a i)
    (α cost : A → ℝ) (hα : ∀ a, 0 ≤ α a)
    (F : ∀ a, (∀ i, 𝓞 K ⧸ r a i) → ℝ) (G : (∀ i, 𝓞 K ⧸ p i) → ℝ)
    {η c δ : ℝ} (hη : 0 ≤ η) (hc' : 0 ≤ c)
    (he : ∀ a, cost a ≤ η * extraError e ρ hq (r a) (hr a) W (F a) u g)
    (hG : ∀ z, ∑ a, α a * reindexExtra p (r a) (ι a) (hι a) (F a) z ≤ c * G z)
    (hd : (𝔼 z, (G z - 1)^2) ≤ δ) :
    ∑ a, α a * cost a ≤ η * (c * (wordError e ρ q hq W u g + 4 * Real.sqrt δ)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (h.average_extraError hs hρ hq hn hc hp W hw ht u g hg hb α
      (fun a => reindexExtra p (r a) (ι a) (hι a) (F a)) G hc' hG hd) hη)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mul_left_comm,← h.extraError_reindex hq hn (hr a) (ι a) (hι a)]
  exact mul_le_mul_of_nonneg_left (he a) (hα a)

end SarnakK.OrdinaryLaw
