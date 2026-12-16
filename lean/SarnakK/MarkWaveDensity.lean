module

public import SarnakK.MarkWaveBound
public import SarnakK.HeckeBridgeSize

/-!
# Passing to uniformly counted progressions

The row size, direction probability and residue modulus enter only
through a single comparison constant. We keep the progression
density explicit, using the dyadic index plus one in place of the
logarithm of the prime scale.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke
open scoped Classical

variable {D V : Type} [Fintype D] [Fintype V] {R : D → Type} [∀ d, Fintype (R d)]
    {q : ∀ d, V → R d} {p : D → ℝ} {ρ a : ℝ}

def density (ρ : ℝ) (B : ∀ d, R d → Prop) : ℝ :=
  ρ * ∑ d, ∑ r, if B d r then (Fintype.card (R d):ℝ)⁻¹ else 0

def Dominates (q : ∀ d, V → R d) (p : D → ℝ) (ρ a : ℝ) : Prop :=
  ∀ B : ∀ d, R d → Prop, total p (marked q B) ≤ a * density ρ B * Fintype.card V

theorem dominates_of_pointwise
    (h : ∀ d r, p d * size q d r ≤
      a * ρ * (Fintype.card (R d):ℝ)⁻¹ * Fintype.card V) :
    Dominates q p ρ a := by
  intro B
  unfold density total
  rw [← mul_assoc]
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d _
  apply Finset.sum_le_sum
  intro r _
  by_cases hb : B d r
  · simpa only [marked,ite_eq_left hb] using h d r
  · simp [marked,hb]

theorem dominant_rows {b C : ℝ}
    (hp : ∀ d, 0 ≤ p d) (hw : ∀ d, p d ≤ b * ρ)
    (hv : ∀ d r, (Fintype.card (R d):ℝ) * size q d r ≤ C * Fintype.card V) :
    Dominates q p ρ (b*C) := by
  apply dominates_of_pointwise
  intro d r
  have : Nonempty (R d) := ⟨r⟩
  have hR : 0 < (Fintype.card (R d):ℝ) := by positivity
  have h : size q d r ≤ C * Fintype.card V * (Fintype.card (R d):ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hR,mul_comm]
    exact hv d r
  refine (mul_le_mul_of_nonneg_left h (hp d)).trans ?_
  refine (mul_le_mul_of_nonneg_right (hw d) ((size_nonneg q d r).trans h)).trans_eq ?_
  ring

theorem Dominates.many [Nonempty V] (h : Dominates q p ρ a)
    {B : ∀ d, R d → Prop} {t : ℝ}
    (ht : t * Fintype.card V < total p (marked q B)) : t < a * density ρ B :=
  lt_of_mul_lt_mul_right (ht.trans_le (h B)) (Nat.cast_nonneg _)

theorem Dominates.few (h : Dominates q p ρ a)
    {B : ∀ d, R d → Prop} {t : ℝ}
    (ht : a * density ρ B ≤ t) : total p (marked q B) ≤ t * Fintype.card V :=
  (h B).trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))

variable {K : Type} [Field K] [NumberField K]
    {A : BallSupply K} {i : ℕ} {ξ c : ℝ} {P : Finset (𝓞 K)}
local notation "dK" => Module.finrank ℚ K

variable (K) in
def ratio (i : ℕ) : ℝ :=
  ((i:ℝ)+1) / ((2^i : ℕ):ℝ)^dK

theorem ratio_pos (i : ℕ) : 0 < ratio K i := by unfold ratio; positivity

theorem cell_weight (h : A.Cell i ξ c P) (hc : 0 < c) (d : ↥P) :
    primeWeight P d.val ≤ 2 * c⁻¹ * ratio K i := by
  have hm : c / ((i:ℝ)+1) ≤ realMass P := h.2.2.1
  have hn : 3/4 * ((2^i : ℕ):ℝ)^dK ≤ OrdinaryLaw.mass d.val :=
    (A.bounds _ d.val (h.1 d.property)).2.1
  rw [primeWeight,← one_div]
  refine (one_div_le_one_div_of_le (by positivity) (mul_le_mul hm hn
    (by positivity) ((by positivity : 0 < c / ((i:ℝ)+1)).le.trans hm))).trans ?_
  unfold ratio
  field_simp
  norm_num

end SarnakK.PrimeTransfer.MarkWave
