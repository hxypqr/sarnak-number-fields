module

public import SarnakK.LawEntropyReady

/-!
# The common slow parameter for prefix recovery

Use exp(u^18) for the auxiliary factors. Its logarithm dominates the
total cost of the suffix but is smaller than the rate at the prefix.
The logarithm of the entire prefix height is in turn smaller than the
rate at the terminal stage.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw.EntropyGrid
open NumberField Hecke Seed CellLaw EntropyScale Filter Topology
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K} {C L : ℕ}
    {P : Source A} {G : Mesh K C L} {u : ℝ}

structure Chain.Slow (B : Chain P G u) (M g ξ κ : ℝ) : Prop where
  first : ξ * (slow u)^6 ≤ Real.exp ((B.plan M g).g (early u))
  last : ξ * (slow u)^3 * (B.height (early u) : ℝ)^6 ≤ Real.exp ((B.plan M g).g (depth u))
  height : (slow u)^2 ≤ B.height (early u)
  penalty : ∀ a l, a+l ≤ slotCount u → ∀ b, (B.block a l).penalty b ≤ slow u
  density : ∀ a l, a+l ≤ slotCount u → ∀ b, κ * (1 + Real.log ((B.block a l).spanSize b)) ≤ slow u

theorem log_base_pos (K : Type) [Field K] [NumberField K] :
    0 < Real.log (base K : ℝ) :=
  Real.log_pos (by exact_mod_cast base_gt K)

theorem log_scale_le {i j : ℕ} (K : Type) [Field K] [NumberField K] (h : i ≤ j) :
    Real.log (scale K i) ≤ j * Real.log (base K : ℝ) := by
  rw [scale,Nat.cast_pow,Real.log_pow]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (log_base_pos K).le

namespace Chain
variable {B : Chain P G u} (h : B.Cheap)
include h

theorem Cheap.log_height (hc : Real.log (base K : ℝ) ≤ Real.exp u) :
    Real.log (B.height (EntropyScale.early u) : ℝ) ≤ Real.exp (7*u) := by
  have hs : (B.start (prefixSize u):ℝ) ≤ Real.exp (6*u) :=
    (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (B.start_pos _))).mp (h.front _ le_rfl)
  refine (log_scale_le K (Nat.div_le_self (B.start (prefixSize u)) 4)).trans ?_
  refine (mul_le_mul hs hc (log_base_pos K).le (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem Cheap.span_log (a l : ℕ) (hl : a+l ≤ slotCount u)
    (b : (B.block a l).Tuple) :
    Real.log ((B.block a l).spanSize b) ≤ Real.exp (u^15) * Real.log (base K : ℝ) := by
  refine (Real.log_le_log ((B.block a l).spanSize_pos b) (B.block_upper a l b)).trans
    ((log_scale_le K (Nat.div_le_self (B.start (a+l)) 8)).trans ?_)
  exact mul_le_mul_of_nonneg_right
    ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr (B.start_pos _))).mp (h.full _ hl))
    (log_base_pos K).le

theorem Cheap.density (hu : 2 ≤ u) {κ : ℝ} (hk : 1 ≤ κ)
    (hc : κ * (1+Real.log (base K:ℝ)) ≤ Real.exp u)
    (a l : ℕ) (hl : a+l ≤ slotCount u) (b : (B.block a l).Tuple) :
    κ * (1 + Real.log ((B.block a l).spanSize b)) ≤ slow u := by
  calc
    _ ≤ κ * (Real.exp (u^15) + Real.exp (u^15) * Real.log (base K:ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (Real.one_le_exp (by positivity))
        (h.span_log a l hl b)) (zero_le_one.trans hk)
    _ = κ * (1+Real.log (base K:ℝ)) * Real.exp (u^15) := by ring
    _ ≤ Real.exp u * Real.exp (u^15) := mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    _ ≤ _ := by
      rw [slow,← Real.exp_add,Real.exp_le_exp]
      have h₁ := le_self_pow₀ B.one (by decide : 15 ≠ (0:ℕ))
      have h₂ : 2 * u^15 ≤ u^16 := by
        rw [pow_succ' u 15]
        exact mul_le_mul_of_nonneg_right hu (by positivity)
      linarith only [h₁,h₂,pow_le_pow_right₀ B.one (by decide : 16 ≤ 18)]

end Chain

theorem slow_height (K : Type) [Field K] [NumberField K] :
    ∀ᶠ n : ℕ in atTop, (slow n)^2 ≤ scale K (initial n/4) := by
  filter_upwards [power_two 2 18,eventually_ge_atTop (1:ℕ)] with n h hn
  let m := (2:ℕ)^n
  have hm : 2 ≤ m := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have h' : 2 * (n:ℝ)^18 ≤ (m:ℝ)^2 := by
    have h₂ : (2:ℝ)^n = m := by simp [m]
    rw [h₂] at h
    exact h.trans (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ m) : 1 ≤ (m:ℝ)) (by decide))
  calc
    _ ≤ allowance m := by
      rw [slow,allowance,← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat]
      exact h'
    _ ≤ allowance m ^ 8 := le_self_pow₀ (allowance_one _) (by decide)
    _ ≤ scale K (2*m^5) := allowance_norm K hm
    _ ≤ _ := (scale_strict K).monotone (by change _ ≤ 64*m^5/4; omega)

private theorem slow_first {g ξ : ℝ} (hu : 1818 ≤ u) (hg : u ≤ g) (hx : ξ ≤ Real.exp u) :
    ξ * (slow u)^6 ≤ Real.exp (g * (13/10:ℝ)^(early u)) := by
  refine le_trans (mul_le_mul_of_nonneg_right hx (by unfold slow; positivity)) ?_
  rw [slow,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_ofNat]
  have h : 1 ≤ u := by linarith
  refine le_trans ?_ ((prefix_growth h (le_refl _)).trans
    (le_mul_of_one_le_left (by positivity) (h.trans hg)))
  have h₂ : 7 ≤ u^2 := by nlinarith
  linarith only [le_self_pow₀ h (by decide : 18 ≠ (0:ℕ)),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ u^18 by positivity)]

private theorem slow_last {g ξ H : ℝ} (hu : 1818 ≤ u) (hg : u ≤ g) (hx : ξ ≤ Real.exp u)
    (he : u^18 ≤ Real.exp u) (hp : 0 ≤ H) (hH : Real.log H ≤ Real.exp (7*u)) :
    ξ * (slow u)^3 * H^6 ≤ Real.exp (g * (13/10:ℝ)^(depth u)) := by
  have hd : H ≤ Real.exp (Real.exp (7*u)) := by
    rcases hp.eq_or_lt with h|h
    · exact h.symm.le.trans (Real.exp_pos _).le
    · exact (Real.log_le_iff_le_exp h).mp hH
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hx
    (by unfold slow; positivity)) (pow_le_pow_left₀ hp hd 6) (by positivity)
    (by unfold slow; positivity)) ?_
  rw [slow,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  push_cast
  have hm := Real.exp_le_exp.mpr (by linarith : u ≤ 7*u)
  have h₁ : 10 * Real.exp (7*u) ≤ Real.exp (20*u) := by
    refine (mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (13*u)] : 10 ≤ Real.exp (13*u)) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have h₂ := (terminal_growth u).trans
    (le_mul_of_one_le_left (by positivity) (show 1 ≤ g by linarith))
  linarith only [hm,h₁,h₂,he,Real.add_one_le_exp u]

theorem slow_tail (P : Source A) (C : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (ξ κ : ℝ) (hκ : 1 ≤ κ) :
    ∀ᶠ n : ℕ in atTop, ∀ {G : Mesh K C (meshSize (Module.finrank ℚ K) c n)},
      ∀ B : Chain P G n, B.first = initial n → ∀ M g : ℝ, (n:ℝ) ≤ g → B.Slow M g ξ κ := by
  filter_upwards [cheap P C hc,slow_height K,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1818:ℝ)),tendsto_natCast_atTop_atTop.eventually (power_exp ξ 0),
    tendsto_natCast_atTop_atTop.eventually (power_exp 1 18),
    tendsto_natCast_atTop_atTop.eventually (power_exp (Real.log (base K:ℝ)) 0),
    tendsto_natCast_atTop_atTop.eventually (power_exp (κ*(1+Real.log (base K:ℝ))) 0)]
    with n hc' hh hn hx he hb hd
  intro G B hB M g hg
  have h := hc' B hB
  simp only [pow_zero,mul_one,one_mul] at hx he hb hd
  rw [← hB] at hh
  exact ⟨slow_first hn hg hx,slow_last hn hg hx he (Nat.cast_nonneg _) (h.log_height hb),
    hh.trans (B.height_lower _),h.block_price hn,h.density (by linarith) hκ hd⟩

end SarnakK.OrdinaryLaw.EntropyGrid
