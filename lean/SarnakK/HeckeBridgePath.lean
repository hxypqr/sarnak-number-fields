module

public import SarnakK.HeckeBridgeSchedule

/-!
# Working backwards from a prescribed final prime scale

A target exponent b is replaced by its base-two logarithm until the
side fits the given initial cube. All lengths are integral powers of
two, including at the first and last steps. No estimate in this file
assumes an upper bound on the number of iterations.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter
open scoped Classical

def pathSide (u : ℕ → ℕ) (k : ℕ) := 2^(16*u k)
def pathGap (u : ℕ → ℕ) (k : ℕ) := 16*(u (k+1)-u k)

structure JumpPath (a b H m : ℕ) (u : ℕ → ℕ) : Prop where
  start : a ≤ u 0
  finish : u m = b
  base : pathSide u 0 ≤ H
  mono : Monotone u
  step : ∀ k < m, u k = Nat.log 2 (u (k+1))

variable {a b H m : ℕ} {u : ℕ → ℕ}

theorem JumpPath.extend (s : JumpPath a b H m u) {d : ℕ}
    (hd : b = Nat.log 2 d) (hle : b ≤ d) :
    JumpPath a d H (m+1) (fun j => if j ≤ m then u j else d) := by
  refine ⟨by simpa using s.start,by simp,by simpa [pathSide] using s.base,?_,?_⟩
  · intro i j hij
    by_cases hj : j ≤ m
    · simp only [ite_eq_left hj,ite_eq_left (hij.trans hj)]
      exact s.mono hij
    simp only [ite_eq_right hj]
    split
    · next hi => exact (s.mono hi).trans (s.finish.le.trans hle)
    exact le_rfl
  intro k hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h|rfl
  · simpa only [ite_eq_left h.le,ite_eq_left (show k+1 ≤ m from h)] using s.step k h
  simp [s.finish,hd]

theorem jumpPath_exists (hH : 2^(16*2^a) ≤ H) (b : ℕ) (hb : a ≤ b) :
    ∃ (m : ℕ) (u : ℕ → ℕ), JumpPath a b H m u := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases he : 2^(16*b) ≤ H
    · exact ⟨0,fun _ => b,hb,rfl,he,monotone_const,fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
    have hc : 2^a < b := by
      by_contra! hn
      exact he ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
        (Nat.mul_le_mul_left _ hn)).trans hH)
    have hp : 0 < b := lt_trans (by positivity) hc
    have hl := Nat.log_lt_self 2 hp.ne'
    obtain ⟨m,u,s⟩ := ih _ hl (Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) hc.le)
    exact ⟨_,_,s.extend rfl hl.le⟩

theorem pathSide_next (hu : Monotone u) (k : ℕ) :
    pathSide u (k+1) = 2^pathGap u k*pathSide u k := by
  unfold pathSide pathGap
  rw [← pow_add,← mul_add,Nat.sub_add_cancel (hu (Nat.le_succ k))]

theorem sixteen_le_pow {n : ℕ} (hn : 8 ≤ n) : 16*n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem JumpPath.gap (s : JumpPath a b H m u) (ha : 8 ≤ a) {k : ℕ} (hk : k < m) :
    2^(u k) ≤ pathGap u k ∧ pathGap u k ≤ 2^(u k + 5) ∧
    2^(u k) ≤ u (k+1) := by
  have h₁ := ha.trans (s.start.trans (s.mono (Nat.zero_le k)))
  have h₂ := h₁.trans (s.mono (Nat.le_succ k))
  have h₃ : 2^(u k) ≤ u (k+1) := by
    rw [s.step k hk]
    exact Nat.pow_log_le_self 2 ((by decide : 0 < 8).trans_le h₂).ne'
  have h₄ : u (k+1) < 2^(u k + 1) := by
    rw [s.step k hk]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have h₅ := sixteen_le_pow h₁
  rw [pow_succ] at h₄
  unfold pathGap
  rw [pow_add]
  exact ⟨by omega,by omega,h₃⟩

theorem pathSide_bounds (hn : 8 ≤ a) {t : ℕ} (ht : 2^a ≤ t) (ht' : t ≤ 2^(a+5)) :
    t^8 ≤ 2^(16*a) ∧ 2^(16*a) ≤ (t+1)^19 ∧ 2^(16*a) ≤ 2^t := by
  refine ⟨(Nat.pow_le_pow_left ht' _).trans ?_,?_,
    Nat.pow_le_pow_right (by decide) ((sixteen_le_pow hn).trans ht)⟩
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [mul_comm 16,pow_mul]
  exact (Nat.pow_le_pow_left (ht.trans (Nat.le_succ _)) _).trans
    (pow_le_pow_right₀ (by omega) (by decide))

theorem JumpPath.room (s : JumpPath a b H m u) (ha : 8 ≤ a) {k w : ℕ} (hk : k < m)
    (hw : w*5 ≤ 2^(u k)) : w*(5*pathGap u k) ≤ 2^b := by
  obtain ⟨_,h₁,h₂⟩ := s.gap ha hk
  have h₃ := ha.trans (s.start.trans (s.mono (Nat.zero_le k)))
  have h₄ := sixteen_le_pow h₃
  have h₅ : u (k+1) ≤ b := (s.mono hk).trans s.finish.le
  rw [← mul_assoc]
  refine (Nat.mul_le_mul hw h₁).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem JumpPath.budget (s : JumpPath a b H m u) (ha : 8 ≤ a) {E : ℕ → ℕ}
    (h₀ : E 0 ≤ 2^a) (hg : ∀ k, E (k+1) ≤ 2^(E k)) {j : ℕ} (hj : j ≤ m) :
    E j ≤ 2^(u j) := by
  induction j with
  | zero => exact h₀.trans (Nat.pow_le_pow_right (by decide) s.start)
  | succ j ih =>
    exact (hg j).trans (Nat.pow_le_pow_right (by decide)
      ((ih (Nat.le_of_succ_le hj)).trans (s.gap ha hj).2.2))

end SarnakK.Hecke
