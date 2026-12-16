module

public import SarnakK.HeckeBridgeDouble

/-!
# A logarithmic size condition for both marks

A common upper bound b on the normalized contribution of one prime
costs b³ in the double-mark estimate. The record count only costs
its logarithm. No relation between the two residue alphabets is needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RecordFit
open scoped Classical BigOperators

structure BandRate (n k : ℕ) (b ε R t : ℝ) : Prop where
  bound : 1 ≤ b
  tolerance : 0 < ε
  clip : 1 ≤ R
  rate : 0 < t
  small : t * (b*R) ≤ 1/2
  entropy : Real.log (2 * (k : ℝ)) ≤ ε/16 * n * t
  variance : 2*t*b*R^2 ≤ ε/16
  tail : 2*(1+b) ≤ ε/2 * R

def bandAllowance (ε : ℝ) : ℝ := (min 1 ε)^4 / 32768

theorem bandAllowance_pos {ε : ℝ} (hε : 0 < ε) : 0 < bandAllowance ε := by
  unfold bandAllowance
  positivity

set_option maxHeartbeats 600000 in
theorem band_rate {n k : ℕ} {b ε : ℝ} (hb : 1 ≤ b) (hε : 0 < ε)
    (h : Real.log (2 * (k : ℝ)) * b^3 ≤ bandAllowance ε * n) :
    ∃ R t, BandRate n k b ε R t := by
  let u := min 1 ε
  have hu : 0 < u := lt_min zero_lt_one hε
  have hu₁ : u ≤ 1 := min_le_left _ _
  have hu₂ : u ≤ ε := min_le_right _ _
  have hb' := zero_lt_one.trans_le hb
  let R := 8*b / u
  let t := u / (32*b*R^2)
  have hR : 1 ≤ R := (le_div_iff₀ hu).mpr (by linarith)
  have hR' := zero_lt_one.trans_le hR
  have ht : 0 < t := by unfold t; positivity
  have he : 2*t*b*R^2 = u/16 := by unfold t; field_simp; ring
  refine ⟨R,t,hb,hε,hR,ht,?_,?_,he.le.trans (by linarith only [hu₂]),?_⟩
  · have h' := mul_le_mul_of_nonneg_left (show R ≤ R^2 by nlinarith only [hR])
      (by positivity : 0 ≤ t*b)
    linarith only [h',he,hu₁]
  · apply le_of_mul_le_mul_right _ (pow_pos hb' 3)
    refine h.trans ?_
    calc
      _ = u/16 * (n : ℝ) * t * b^3 := by
        change u^4 / 32768 * (n : ℝ) = _
        unfold t R
        field_simp; ring
      _ ≤ _ := by gcongr
  · have h' : u/2 * R = 4*b := by unfold R; field_simp; ring
    linarith only [hb,h',mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu₂ (by norm_num : (0:ℝ) ≤ 2)) hR'.le]

variable {n k : ℕ} {b ε R t d A : ℝ}

theorem BandRate.admits (h : BandRate n k b ε R t) (hd : d ≤ b)
    (hA : 0 ≤ A) (ha : A ≤ R) : t * (d*A) ≤ 1/2 :=
  (mul_le_mul_of_nonneg_left (mul_le_mul hd ha hA (zero_le_one.trans h.bound)) h.rate.le).trans
    h.small

theorem BandRate.charge (h : BandRate n k b ε R t) (hd : d ≤ b)
    (hA : 0 ≤ A) (ha : A ≤ R) :
    2 * maxCharge n k d A t ≤ ε/4 * n := by
  have hb := zero_lt_one.trans_le h.bound
  have ht := h.rate
  have hv : 2*t*d*A^2 ≤ ε/16 := by
    refine le_trans ?_ h.variance
    rw [mul_assoc (2*t),mul_assoc (2*t)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hd (pow_le_pow_left₀ hA ha _) (sq_nonneg _) hb.le)
      (by positivity)
  unfold maxCharge
  rw [← mul_div_assoc,div_le_iff₀ ht]
  linarith only [h.entropy,mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (n : ℝ)*t)]

theorem BandRate.discard (h : BandRate n k b ε R t) (hd : d ≤ b) :
    (n : ℝ) * ((1 + d) / R * 2) ≤ ε/2 * n := by
  rw [mul_comm (ε/2)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [div_mul_eq_mul_div,div_le_iff₀ (zero_lt_one.trans_le h.clip)]
  linarith only [hd,h.tail]

variable {I I' V J : Type} [Fintype I] [Fintype I'] [Fintype V]
    [Fintype J] [Nonempty J] [DecidableEq I] [DecidableEq I']
    {Z : I → Type} {U : I' → Type}
    [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]
    [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)]
    {q : ∀ i, V → Z i} {r : ∀ i, V → U i}
    {a : I → ℝ} {a' : I' → ℝ} {e : ℝ}

theorem BandRate.single (h : BandRate (Fintype.card V) (Fintype.card J) b ε R t)
    (g : ShortBand q a d) (hd : d ≤ b)
    (f : J → V → ℂ) (hf : ∀ j v, ‖f j v‖ ≤ 1) (pick : (∀ i, Z i) → J) :
    (𝔼 z, ‖blockError q a z (f (pick z))‖) ≤ ε * Fintype.card V := by
  refine (g.complex_max f hf zero_le_one h.rate (h.admits hd zero_le_one h.clip) pick).trans ?_
  refine (h.charge hd zero_le_one h.clip).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [h.tolerance]) (Nat.cast_nonneg _)

theorem BandRate.pair (h : BandRate (Fintype.card V) (Fintype.card J) b ε R t)
    (g : ShortBand q a d) (g' : ShortBand r a' e) (hd : d ≤ b) (he : e ≤ b)
    (f : J → V → ℂ) (hf : ∀ j v, ‖f j v‖ ≤ 1)
    (pick : (∀ i, Z i) → (∀ i, U i) → J) :
    (𝔼 z, 𝔼 y, ‖pairError q a r a' z y (f (pick z y))‖) ≤ ε * Fintype.card V := by
  have hR := zero_lt_one.trans_le h.clip
  have hs := h.admits hd zero_le_one h.clip
  rw [mul_one] at hs
  refine (g.pair_max g' f hf hR h.rate h.rate hs (h.admits he hR.le le_rfl) pick).trans ?_
  linarith only [h.charge hd zero_le_one h.clip,h.charge he hR.le le_rfl,h.discard hd]

end SarnakK.RecordFit
