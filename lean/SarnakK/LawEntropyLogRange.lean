module

public import SarnakK.LawEntropyLaunch

/-!
# Growth of the prime range exponents

A prefix slot adds at most a fixed multiple of (log u)^10 to the
logarithm of the dyadic index. The remaining slots use the polynomial
quota. These estimates are uniform over all choices of cells.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw.EntropyGrid
open NumberField Hecke Seed CellLaw EntropyScale Filter Topology
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K} {C L : ℕ}
    {P : Source A} {G : Mesh K C L} {u : ℝ}

def Source.increment (P : Source A) := 5 + 4 / P.c

theorem Source.increment_pos (P : Source A) : 0 < P.increment := by
  have h := P.pos
  unfold increment
  positivity

namespace Chain
variable (B : Chain P G u)

include B in
theorem quota_one (i : ℕ) : 1 ≤ quota u i := by
  unfold quota
  split
  · exact one_le_pow₀ B.log
  · exact one_le_pow₀ (B.one.trans (slotCount_lower B.one B.log))

theorem log_step (i : ℕ) : Real.log (B.start (i+1)) ≤
    Real.log (B.start i) + P.increment * quota u i := by
  let v := quota u i
  let k := ⌈4*v/P.c⌉₊
  have hp := P.pos
  have hu : 1 ≤ v := B.quota_one i
  have hs := B.start_pos i
  have hk : (k:ℝ) ≤ 4*v/P.c+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hn : ((B.start (i+1) : ℕ):ℝ) = 2^(4+k) * (B.start i:ℝ) := by
    rw [start,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
      pow_add,← mul_assoc]
    rw [show (2:ℝ)^4 = 16 by norm_num]
  rw [hn,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h : (4+(k:ℝ)) * Real.log 2 ≤ 4+(k:ℝ) := mul_le_of_le_one_right (by positivity) h₂
  change _ ≤ _ + (5+4/P.c) * v
  rw [div_eq_mul_inv] at hk ⊢
  linarith only [hu,h,hk]

theorem log_start (i : ℕ) {v : ℝ} (hv : ∀ t < i, quota u t ≤ v) :
    Real.log (B.start i) ≤ Real.log (B.first:ℝ) + i * (P.increment * v) := by
  induction i with
  | zero => simp [start]
  | succ i ih =>
    have h := ih (fun t ht => hv t (Nat.lt_succ_of_lt ht))
    refine (B.log_step i).trans ?_
    rw [Nat.cast_succ]
    linarith only [h,mul_le_mul_of_nonneg_left (hv i (Nat.lt_succ_self i)) P.increment_pos.le]

theorem log_prefix {i : ℕ} (hi : i ≤ prefixSize u) :
    Real.log (B.start i) ≤ Real.log (B.first:ℝ) + (606 * P.increment) * (Real.log u)^12 := by
  refine (B.log_start i (v := (Real.log u)^10) (fun t ht => ?_)).trans ?_
  · rw [quota,ite_eq_left (ht.trans_le hi)]
  refine add_le_add le_rfl ?_
  have hp := P.increment_pos
  have hl := B.log
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hi).trans (prefixSize_upper hl))
    (by positivity : 0 ≤ P.increment * (Real.log u)^10)).trans_eq ?_
  ring

theorem log_all {i : ℕ} (hi : i ≤ slotCount u) :
    Real.log (B.start i) ≤ Real.log (B.first:ℝ) + (606^7 * P.increment) * u^14 := by
  refine (B.log_start i (fun t _ => quota_le B.one B.log t)).trans (add_le_add le_rfl ?_)
  have hp := P.increment_pos
  have hu := B.one
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hi).trans (count_le hu B.log))
    (by positivity : 0 ≤ P.increment * (606^6*u^12))).trans_eq ?_
  ring

end Chain

theorem ranges_small (P : Source A) :
    ∀ᶠ n : ℕ in atTop, ∀ {C L : ℕ} {G : Mesh K C L}, ∀ B : Chain P G n, B.first = initial n →
      (∀ i ≤ prefixSize n, Real.log (B.start i) ≤ 6 * n) ∧
      (∀ i ≤ slotCount n, Real.log (B.start i) ≤ (n:ℝ)^15) := by
  filter_upwards [initial_log,tendsto_natCast_atTop_atTop.eventually
    (power_log (mul_pos (by norm_num : (0:ℝ)<606) P.increment_pos) 12),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (5+606^7*P.increment))]
    with n h₀ hp hn
  intro C L G B hb
  rw [← hb] at h₀
  refine ⟨fun i hi => (B.log_prefix hi).trans (by linarith only [h₀,hp]),?_⟩
  intro i hi
  refine (B.log_all hi).trans ?_
  have hu := B.one
  have h : (n:ℝ) ≤ (n:ℝ)^14 := le_self_pow₀ hu (by decide)
  linarith only [h,h₀,mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (n:ℝ)^14)]

end SarnakK.OrdinaryLaw.EntropyGrid
