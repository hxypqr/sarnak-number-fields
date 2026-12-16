module

public import SarnakK.PrefixBridgeStage

/-!
# The prefix storage budget

Write Z = P^d. The allocation for a stored word consists of the
record logarithm W, the term Z/H^12, the residue budget H log(2H),
and the offset log(2ZH). The aggregate rate vanishes after allowing
O(H^2) prefix choices and a bounded number of tiles. The last two
hypotheses on rates separate the scale growth from the final list size.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

theorem prefix_scaled_log {M : ℝ} (hm : 1 ≤ M) : 1 ≤ 2 * Real.log (2*M) := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < (2:ℝ) by norm_num)
  have h' := Real.log_le_log (show 0 < (2:ℝ) by norm_num) (show 2 ≤ 2*M by linarith)
  linarith

theorem prefix_scaled_log_limit {H M P : ℕ → ℝ} {D : ℕ}
    (h : Tendsto (fun n => ((H n)^5 * Real.log (2*M n)) * Real.log (P n) / (P n)^D)
      atTop (𝓝 0)) :
    Tendsto (fun n => ((H n)^5 * (2 * Real.log (2*M n))) * Real.log (P n) / (P n)^D)
      atTop (𝓝 0) := by
  have ht := h.const_mul 2
  rw [mul_zero] at ht
  exact ht.congr' (Eventually.of_forall fun _ => by dsimp; ring)

def prefixRoom (H Z W : ℝ) : ℝ :=
  W + Z/H^12 + H*Real.log (2*H) + Real.log (2*Z*H)

theorem prefixRoom_nonneg {H Z W : ℝ} (hh : 1 ≤ H) (hz : 1 ≤ Z) (hw : 1 ≤ W) :
    0 ≤ prefixRoom H Z W := by
  have h₀ : 1 ≤ 2*H := by linarith
  have h₁ : 1 ≤ 2*Z*H := one_le_mul_of_one_le_of_one_le (by linarith) hh
  exact add_nonneg (add_nonneg (add_nonneg (zero_le_one.trans hw) (by positivity))
    (mul_nonneg (zero_le_one.trans hh) (Real.log_nonneg h₀))) (Real.log_nonneg h₁)

theorem prefixRoom_budget {D : ℕ} {P H W : ℝ} (hp : 1 ≤ P) (hh : 1 ≤ H) (hw : 1 ≤ W)
    (hl : Real.log P ≤ H) :
    H^2 * prefixRoom H (P^D) W ≤ (D + 5 : ℝ) * (H^5 * W) + P^D/H := by
  have hp' : 0 < P := zero_lt_one.trans_le hp
  have hh' : 0 < H := zero_lt_one.trans_le hh
  have hw' : 0 < W := zero_lt_one.trans_le hw
  have h₁ : Real.log (2*H) ≤ 2*H :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)
  have h₂ : Real.log (2 * P^D * H) ≤ (D + 2 : ℝ) * H := by
    rw [show 2 * P^D * H = 2 * H * P^D by ring,Real.log_mul (by positivity)
      (by positivity),Real.log_pow]
    linarith only [h₁,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg D)]
  have hd : H^2 * (P^D/H^12) ≤ P^D/H := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hh']
    calc
      _ = P^D * H^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (by norm_num)) (by positivity)
  have he (n : ℕ) (hn : n ≤ 5) : H^n ≤ H^5 * W :=
    (pow_le_pow_right₀ hh hn).trans (le_mul_of_one_le_right (by positivity) hw)
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hh (by norm_num : 2 ≤ 5)) hw'.le
  unfold prefixRoom
  linarith only [ht,hd,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ H^3 by positivity),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg H),he 4 (by norm_num),
    mul_le_mul_of_nonneg_left (he 3 (by norm_num)) (show 0 ≤ (D + 2 : ℝ) by positivity)]

theorem prefix_budget_limit {D : ℕ} {P H W c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ n, 1 ≤ P n) (hh : ∀ n, 1 ≤ H n) (hw : ∀ n, 1 ≤ W n)
    (hn : ∀ n, 0 ≤ c n)
    (hc : ∀ᶠ n in atTop, c n ≤ C * ((H n)^2 * prefixRoom (H n) ((P n)^D) (W n)))
    (ht : Tendsto (fun n => Real.log (P n) / H n) atTop (𝓝 0))
    (hs : Tendsto (fun n => ((H n)^5 * W n) * Real.log (P n) / (P n)^D) atTop (𝓝 0)) :
    Tendsto (fun n => c n * Real.log (P n) / (P n)^D) atTop (𝓝 0) := by
  have h := (((hs.const_mul (D + 5 : ℝ)).add ht).const_mul C)
  simp only [mul_zero,add_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · exact Eventually.of_forall fun n => div_nonneg
      (mul_nonneg (hn n) (Real.log_nonneg (hp n))) (pow_nonneg (zero_le_one.trans (hp n)) _)
  filter_upwards [hc,ht.eventually (gt_mem_nhds zero_lt_one)] with n hcn hln
  have hp' := zero_lt_one.trans_le (hp n)
  have hh' := zero_lt_one.trans_le (hh n)
  have hl := (div_lt_one hh').mp hln
  have hle := hcn.trans (mul_le_mul_of_nonneg_left
    (prefixRoom_budget (D := D) (hp n) (hh n) (hw n) hl.le) hC)
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (Real.log_nonneg (hp n))) (by positivity)).trans_eq ?_
  field_simp

theorem prefix_code_bound {ι : Type} [Fintype ι] (offset size : ι → ℝ)
    {Q T X H B : ℝ} (hh : 1 ≤ H) (hb : 0 ≤ B) (hx : 0 ≤ X)
    (hc : (Fintype.card ι : ℝ) ≤ B*H^2) (hq : Q ≤ B*X)
    (ht : 0 ≤ T) (ht' : T ≤ B)
    (ho : ∀ i, offset i ≤ B*X) (hs : ∀ i, size i ≤ B*X) :
    Q + (∑ i, (offset i + T * size i)) ≤ (B+B*(B+B*B)) * (H^2 * X) := by
  have h₁ : Q ≤ H^2 * (B*X) :=
    hq.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hh))
  have h₂ (i : ι) : offset i + T * size i ≤ B*X + B*(B*X) :=
    add_le_add (ho i) ((mul_le_mul_of_nonneg_left (hs i) ht).trans
      (mul_le_mul_of_nonneg_right ht' (by positivity)))
  refine (add_le_add h₁ (Finset.sum_le_sum fun i _ => h₂ i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (by positivity))).trans_eq ?_
  ring

section
variable {ι : Type} {D : PrefixBundle e ι} (B : PrefixStorage D)

def PrefixStorage.wordLog (i : ι) : ℝ :=
  letI := B.codes i
  Real.log (Fintype.card (B.J i))

theorem PrefixStorage.cost_nonneg [Fintype ι] [Nonempty ι] : 0 ≤ B.cost := by
  let _ := B.cards.book.codeType
  let _ := B.cards.book.inhabited
  rw [← B.cost_eq,← B.cards.book.cost_eq]
  apply Real.log_nonneg
  exact_mod_cast (show 1 ≤ Fintype.card B.cards.book.Code from Fintype.card_pos)

theorem PrefixStorage.cost_bound [Fintype ι] {H X C : ℝ}
    (hh : 1 ≤ H) (hC : 0 ≤ C) (hx : 0 ≤ X)
    (hc : (Fintype.card ι : ℝ) ≤ C*H^2)
    (hq : Real.log (Ideal.absNorm B.q) ≤ C*X)
    (ht : ((tiles e (B.M+1)).card : ℝ) ≤ C)
    (ho : ∀ i, Real.log ((cube e (B.H i)).card : ℝ) ≤ C*X)
    (hs : ∀ i, B.wordLog i ≤ C*X) :
    B.cost ≤ (C+C*(C+C*C)) * (H^2 * X) :=
  prefix_code_bound _ _ hh hC hx hc hq (Nat.cast_nonneg _) ht ho hs

end

variable {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : BallSupply K}
    {L : UpperBox e Ω R U A}

def PrefixStage.count {P : ℕ} (S : PrefixStage L P) : ℝ :=
  letI := S.finite
  Fintype.card S.I

set_option maxHeartbeats 1200000 in
theorem prefix_stage_rate {P : ℕ → ℕ} (S : ∀ n, PrefixStage L (P n))
    (H W : ℕ → ℝ) (hh : ∀ n, 1 ≤ H n) (hw : ∀ n, 1 ≤ W n)
    {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n, (S n).count ≤ C*(H n)^2)
    (hq : ∀ n, Real.log (Ideal.absNorm (S n).B.q) ≤
      C*prefixRoom (H n) ((P n : ℝ)^dK) (W n))
    (ht : ∀ n, ((tiles e ((S n).B.M+1)).card : ℝ) ≤ C)
    (ho : ∀ n i, Real.log ((cube e ((S n).B.H i)).card : ℝ) ≤
      C*prefixRoom (H n) ((P n : ℝ)^dK) (W n))
    (hs : ∀ n i, (S n).B.wordLog i ≤ C*prefixRoom (H n) ((P n : ℝ)^dK) (W n))
    (htop : Tendsto (fun n => Real.log (P n : ℝ) / H n) atTop (𝓝 0))
    (hword : Tendsto (fun n => ((H n)^5 * W n) * Real.log (P n : ℝ) /
      (P n : ℝ)^dK) atTop (𝓝 0)) :
    Tendsto (fun n => (S n).cost * Real.log (P n : ℝ) / (P n : ℝ)^dK) atTop (𝓝 0) := by
  have hp (n : ℕ) : 1 ≤ (P n : ℝ) := by
    exact_mod_cast (show 1 ≤ P n from (S n).pos)
  let _ := fun n => (S n).finite
  let _ := fun n => (S n).inh
  refine prefix_budget_limit (C := C+C*(C+C*C)) (by positivity)
    hp hh hw (fun n => (S n).B.cost_nonneg) ?_ htop hword
  exact Eventually.of_forall fun n => (S n).B.cost_bound (hh n) hC
    (prefixRoom_nonneg (hh n) (one_le_pow₀ (hp n)) (hw n)) (hc n) (hq n) (ht n) (ho n) (hs n)

end SarnakK.OrdinaryLaw