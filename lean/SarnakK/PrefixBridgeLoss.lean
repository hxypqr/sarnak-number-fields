module

public import SarnakK.PrefixBridgeBoxes

/-!
# Passing an averaged fit through the prefix

The fitting estimate can depend on the cell tuple. After removing
the top mark, the volume increase is exactly the ratio 4·3^(d−1)
times the lower volume. Bounding the latter by the minimum divisor
norm recovers the original tuple probabilities. Only their weighted
mean error is needed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke PrimeTransfer Metric CellLaw Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
local notation "dK" => Module.finrank ℚ K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A₀ : BallSupply K} {L : UpperBox e Ω R U A₀}

theorem prefix_path_loss {w s u l d E m t η A M : ℝ}
    (hw : 0 ≤ w) (hs : 0 < s) (hd : 0 ≤ d) (hl : 0 ≤ l)
    (hA : 0 ≤ A) (ht : 0 ≤ t) (hη : 0 ≤ η)
    (hr : u / d = A * l) (hb : l ≤ M * s) (he : E ≤ u * t) (hm : m ≤ η) :
    w / s * (E / d) + w / s * (4 * (l * m)) ≤ M * (A * (w*t) + 4*(w*η)) := by
  have hw' : 0 ≤ w/s := div_nonneg hw hs.le
  calc
    _ ≤ w / s * (u * t / d) + w / s * (4 * (l * η)) :=
      add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he hd) hw')
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hm hl) (by norm_num)) hw')
    _ = w / s * (A * t + 4 * η) * l := by
      rw [mul_div_right_comm,hr]
      ring
    _ ≤ w / s * (A * t + 4 * η) * (M*s) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp

theorem prefix_sum_loss {ι : Type} [Fintype ι] (w t g : ι → ℝ)
    {η A M : ℝ} (hw : ∑ i, w i = 1)
    (h : ∀ i, g i ≤ M * (A * (w i*t i) + 4*(w i*η))) :
    (∑ i, g i) ≤ M * (A * (∑ i, w i*t i) + 4*η) := by
  refine (Finset.sum_le_sum (fun i _ => h i)).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.sum_mul,hw,one_mul]

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    {J : S → Type} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    {P : Labels J I → Ideal (𝓞 K)} {m : A → Ideal (𝓞 K)} {F : PrefixFrame P m}
    {B : (∀ s, J s) → PrefixAligned e} {N : ℕ}

variable [∀ t, Fintype (𝓞 K ⧸ P t)] [∀ t, Nontrivial (𝓞 K ⧸ P t)]
    [∀ s j, Nontrivial (I s j)] (X : PrefixBoxes L N F B)

set_option maxHeartbeats 1600000 in
theorem PrefixBoxes.loss_mean (hR : Tendsto R (U : Filter ℕ) atTop)
    {C η : ℝ} (hk : ∀ j, (X.k j : ℝ)^dK ≤ C * F.scale j)
    (hη : 0 ≤ η) (hm : F.missing ≤ η)
    (t : (∀ s, J s) → ℝ) (ht : ∀ j, 0 ≤ t j)
    (he : ∀ j, X.stage.marked j ≤ (L.law (3*N*X.k j) : Measure Y).real Set.univ * t j) :
    X.stage.loss ≤ ((2*L.B)^dK * C) *
      ((4/3 * (3:ℝ)^dK) * (∑ j : (∀ s, J s), (∏ s, F.p s (j s)) * t j) + 4*η) := by
  let w := fun j : (∀ s, J s) => ∏ s, F.p s (j s)
  let g := fun j : (∀ s, J s) =>
    (X.stage.G j).top (A₀.T N) (3/4 * (N : ℝ)^dK) (X.stage.σ j) + (X.stage.G j).discard
  refine prefix_sum_loss w t g (prefix_tuple_mass F.p F.mass) ?_
  intro j
  have hw : 0 ≤ w j := Finset.prod_nonneg fun s _ => F.pos s (j s)
  have hn : 0 < 3*N*X.k j := Nat.mul_pos (Nat.mul_pos (by decide) X.positive) (X.pos j)
  have hr : (L.law (3*N*X.k j) : Measure Y).real Set.univ / (3/4 * (N : ℝ)^dK) =
      (4/3 * (3:ℝ)^dK) * (L.law (X.k j) : Measure Y).real Set.univ := by
    rw [L.mass hR hn,L.mass hR (X.pos j)]
    simpa only [div_one,one_mul] using
      prefix_box_ratio dK N (X.k j) X.positive 1 1 ((2*L.B)^dK)
  have hb : (L.law (X.k j) : Measure Y).real Set.univ ≤ ((2*L.B)^dK * C) * F.scale j := by
    rw [L.mass hR (X.pos j),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hk j) (pow_nonneg (mul_nonneg (by norm_num) L.pos.le) _)
  exact prefix_path_loss hw (F.positive j) (by positivity) measureReal_nonneg (by positivity)
    (ht j) hη hr hb (he j) hm

end SarnakK.OrdinaryLaw
