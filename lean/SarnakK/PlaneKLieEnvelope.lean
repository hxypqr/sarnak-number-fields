module

public import SarnakK.PlaneKLieScale

/-!
# From quasipolynomial complexity to a uniform interval budget

We use δ = (4z)⁻¹ so that even z = 1 satisfies the strict upper
restriction δ < 1/2 in the inverse theorem. The logarithm is truncated
below at exp(exp(1)), as in the source.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Lie
open Malcev PrimeTransfer PrimeTransfer.MarkWave MvPolynomial
open scoped Classical BigOperators

variable {σ : Type} {r s M D a b n : ℕ}

def cutoff (δ : ℝ) := max (Real.log δ⁻¹) (Real.exp (Real.exp 1))

def threshold (z : ℕ) : ℝ := (4*(z:ℝ))⁻¹

theorem threshold_bounds {z : ℕ} (hz : 0 < z) :
    0 < threshold z ∧ threshold z < 1/2 ∧ threshold z ≤ (z:ℝ)⁻¹/2 := by
  have hz' : 1 ≤ (z:ℝ) := by exact_mod_cast hz
  have hz₀ := zero_lt_one.trans_le hz'
  unfold threshold
  refine ⟨by positivity,?_,?_⟩
  · rw [← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  rw [← one_div,← one_div,div_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

def cap (c : ℕ) (δ : ℝ) := ⌈Real.exp (cutoff δ ^ c)⌉₊

theorem cap_pos (c : ℕ) (δ : ℝ) : 0 < cap c δ :=
  Nat.ceil_pos.mpr (Real.exp_pos _)

theorem cutoff_pos (δ : ℝ) : 0 < cutoff δ :=
  lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)

theorem embed_cutoff {d z : ℕ} (h₀ : 3 ≤ d) (hd : ⌈Real.exp (Real.exp 1)⌉₊ ≤ d) :
    cutoff (threshold z) ≤ ((z+2:ℕ)^d : ℕ) := by
  have h : (4:ℝ) * z ≤ ((z+2:ℕ)^d : ℕ) := by
    have h₁ : 4*z ≤ (z+2)^2 := by nlinarith
    exact_mod_cast h₁.trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ d))
  have h' : d ≤ (z+2)^d := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) d)
  unfold cutoff threshold
  rw [inv_inv]
  exact max_le ((Real.log_le_self (by positivity)).trans h)
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (hd.trans h')))

theorem exp_le_binary (x : ℝ) {P : ℕ} (hx : x ≤ P) :
    ⌈Real.exp x⌉₊ ≤ 2^(P*2) := by
  apply Nat.ceil_le.mpr
  refine (Real.exp_le_exp.mpr hx).trans ?_
  rw [← mul_one (P:ℝ),Real.exp_nat_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_comm P,pow_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _

variable {T : Series} {z c : ℕ}

def baseIndex (T : Series) (s : ℕ) :=
  8 + (s+1) + T.height + T.height.factorial + (T.cost+2) + ⌈Real.exp (Real.exp 1)⌉₊

def orderIndex (T : Series) (s c : ℕ) := baseIndex T s * (c+1) + 1

theorem room_of_cutoff (T : Series) (s : ℕ) {r z c : ℕ}
    (hr : (r:ℝ) ≤ cutoff (threshold z) ^ c) :
    Room T r s (cap c (threshold z)) ((z+2)^orderIndex T s c) := by
  let d := baseIndex T s
  let p := orderIndex T s c
  have hd : d ≤ p := by unfold p orderIndex d; exact
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos c)).trans (Nat.le_succ _)
  have h₀ : d ≤ (z+2)^p :=
    hd.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) p))
  have hc : cutoff (threshold z)^c ≤ ((z+2:ℕ)^(d*c) : ℕ) := by
    rw [pow_mul,Nat.cast_pow]
    exact pow_le_pow_left₀ (cutoff_pos _).le
      (embed_cutoff (by unfold d baseIndex; omega) (by unfold d baseIndex; omega)) _
  have hp : (z+2)^(d*c) * 2 ≤ (z+2)^p := by
    refine (Nat.mul_le_mul_left _ (show 2 ≤ z+2 by omega)).trans ?_
    rw [← pow_succ]
    apply Nat.pow_le_pow_right (by omega)
    unfold p orderIndex d
    rw [Nat.mul_succ]
    omega
  have hdim := Nat.cast_le.mp (hr.trans hc)
  have hm := exp_le_binary _ hc
  change Room T r s _ ((z+2)^p)
  unfold d baseIndex at h₀
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    hm.trans (Nat.pow_le_pow_right (by decide) hp)⟩

end SarnakK.Hecke.CoordinateInverse.Lie
