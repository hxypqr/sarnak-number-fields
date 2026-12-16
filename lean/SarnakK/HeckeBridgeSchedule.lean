module

public import SarnakK.HeckeBridgeAligned

/-!
# Explicit compatible dyadic lengths

Writing the side as 2^(16a) lets the gap to the next side be exactly
16 * 2^a. The next index is a + 2^a. The same formula at the final
layer supplies the lower endpoint of the late prime interval.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem gridRadius_mono (K : Type) [Field K] [NumberField K] :
    Monotone (gridRadius K) := by
  intro i j hij
  rw [gridRadius,gridRadius,Real.exp_le_exp]
  exact pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hij)) _

structure JumpSchedule (K : Type) [Field K] [NumberField K]
    (p : ℕ → JumpLimits) (N : ℕ → ℕ) (D m t H : ℕ) (X : ℝ)
    (h ℓ : ℕ → ℕ) (Y : ℝ) : Prop where
  base : h 0 ≤ H
  center : (h 0:ℝ)*Y = X
  positive : 0 < Y
  dyadic : ∀ k, ∃ a : ℕ, h k = 2^a
  next : ∀ k, h (k+1) = 2^ℓ k*h k
  early : ∀ k < m, N k ≤ ℓ k ∧ ℓ k^8 ≤ h k ∧ h k ≤ (ℓ k+1)^19 ∧ h k ≤ 2^ℓ k ∧
    (p k).width*(5*ℓ k) ≤ t ∧ gridRadius K ((p k).width*(5*ℓ k)) ≤ Y
  late : t^8 ≤ h m ∧ h m ≤ (t+1)^19 ∧ h m ≤ 2^t ∧ D^7 ≤ t

theorem JumpSchedule.terminal {p N D m t H X h ℓ Y} (s : JumpSchedule K p N D m t H X h ℓ Y)
    {i : ℕ} (hi : i ∈ Finset.Ico t (D*t)) :
    (i+1)^7 ≤ h m ∧ h m ≤ (i+1)^19 ∧ h m ≤ 2^i := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := s.late
  refine ⟨?_,h₂.trans (Nat.pow_le_pow_left (Nat.succ_le_succ hl) _),
    h₃.trans (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hl)⟩
  calc
    _ ≤ (D*t)^7 := Nat.pow_le_pow_left hu _
    _ ≤ t*t^7 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ h₄
    _ = t^8 := (pow_succ' t 7).symm
    _ ≤ _ := h₁

def jumpIndex (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k+1 => jumpIndex a k + 2^(jumpIndex a k)

def jumpSide (a k : ℕ) : ℕ := 2^(16*jumpIndex a k)
def jumpGap (a k : ℕ) : ℕ := 16 * 2^(jumpIndex a k)

theorem jumpIndex_mono (a : ℕ) : Monotone (jumpIndex a) :=
  monotone_nat_of_le_succ fun k => by rw [jumpIndex]; exact Nat.le_add_right _ _

theorem jumpGap_mono (a : ℕ) : Monotone (jumpGap a) :=
  fun _ _ h => Nat.mul_le_mul_left 16
    (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (jumpIndex_mono a h))

theorem jumpIndex_le (a k : ℕ) : a ≤ jumpIndex a k :=
  jumpIndex_mono a (Nat.zero_le k)

theorem jumpGap_ge (a k : ℕ) : a ≤ jumpGap a k :=
  (jumpIndex_le a k).trans (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (by decide)))

theorem jumpSide_next (a k : ℕ) : jumpSide a (k+1) = 2^(jumpGap a k)*jumpSide a k := by
  simp only [jumpSide,jumpGap,jumpIndex,mul_add,pow_add]
  exact mul_comm _ _

theorem jumpSide_bounds {a : ℕ} (ha : 4 ≤ a) (k : ℕ) :
    jumpGap a k^8 ≤ jumpSide a k ∧ jumpSide a k ≤ (jumpGap a k+1)^19 ∧
    jumpSide a k ≤ 2^jumpGap a k := by
  have hk := ha.trans (jumpIndex_le a k)
  have hl : (2:ℕ)^(jumpIndex a k) ≤ jumpGap a k :=
    Nat.le_mul_of_pos_left _ (by decide)
  refine ⟨?_,?_,pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ))
    (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)⟩
  · change ((2:ℕ)^4 * 2^(jumpIndex a k))^8 ≤ 2^(16*jumpIndex a k)
    rw [← pow_add,← pow_mul]
    exact pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (by omega)
  unfold jumpSide
  rw [mul_comm, pow_mul]
  exact (Nat.pow_le_pow_left (hl.trans (Nat.le_succ _)) _).trans
    (pow_le_pow_right₀ (by omega) (by decide))

theorem jumpGap_room {a k w : ℕ} (hw : w*5 ≤ 2^(jumpIndex a k)) :
    w*(5*jumpGap a k) ≤ jumpGap a (k+1) := by
  rw [← mul_assoc,mul_comm (w*5),jumpGap,jumpGap,jumpIndex,pow_add,← mul_assoc 16]
  exact Nat.mul_le_mul_left _ (hw.trans Nat.lt_two_pow_self.le)

theorem jumpSchedule_of_bounds {p : ℕ → JumpLimits} {N : ℕ → ℕ} {D m H a : ℕ} {X Y : ℝ}
    (ha : 4 ≤ a) (hD : D^7 ≤ jumpGap a m)
    (hN : ∀ k < m, N k ≤ jumpGap a k ∧ (p k).width*5 ≤ 2^(jumpIndex a k))
    (hH : jumpSide a 0 ≤ H) (hX : (jumpSide a 0:ℝ)*Y = X)
    (hY : gridRadius K (jumpGap a m) ≤ Y) :
    JumpSchedule K p N D m (jumpGap a m) H X (jumpSide a) (jumpGap a) Y := by
  refine ⟨hH,hX,(Real.exp_pos _).trans_le hY,fun k => ⟨16*jumpIndex a k,rfl⟩,
    jumpSide_next a,?_,?_⟩
  · intro k hk
    obtain ⟨hn,hw⟩ := hN k hk
    have hb := (jumpGap_room hw).trans (jumpGap_mono a hk)
    obtain ⟨h₁,h₂,h₃⟩ := jumpSide_bounds ha k
    exact ⟨hn,h₁,h₂,h₃,hb,(gridRadius_mono K hb).trans hY⟩
  obtain ⟨h₁,h₂,h₃⟩ := jumpSide_bounds ha m
  exact ⟨h₁,h₂,h₃,hD⟩

/-- A single explicit initial cutoff suffices for unboundedly many jumps
when the stage thresholds are dominated by one exponential per stage. -/
theorem jumpIndex_budget {a : ℕ} {E : ℕ → ℕ} (he : E 0 ≤ 2^a)
    (hg : ∀ j, E (j+1) ≤ 2^(E j)) (k : ℕ) : E k ≤ 2^(jumpIndex a k) := by
  induction k with
  | zero => exact he
  | succ k ih =>
    rw [jumpIndex]
    exact (hg k).trans (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ))
      (ih.trans (Nat.le_add_left _ _)))

theorem jumpSchedule_of_envelope {p : ℕ → JumpLimits} {N E : ℕ → ℕ} {D m H a : ℕ} {X Y : ℝ}
    (ha : 4 ≤ a) (hD : D^7 ≤ jumpGap a m)
    (hE : E 0 ≤ 2^a) (hg : ∀ j, E (j+1) ≤ 2^(E j))
    (hN : ∀ k < m, max (N k) ((p k).width*5) ≤ E k)
    (hH : jumpSide a 0 ≤ H) (hX : (jumpSide a 0:ℝ)*Y = X)
    (hY : gridRadius K (jumpGap a m) ≤ Y) :
    JumpSchedule K p N D m (jumpGap a m) H X (jumpSide a) (jumpGap a) Y := by
  refine jumpSchedule_of_bounds ha hD (fun k hk => ?_) hH hX hY
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ((hN k hk).trans (jumpIndex_budget hE hg k))
  exact ⟨h₁.trans (Nat.le_mul_of_pos_left _ (by decide)),h₂⟩

end SarnakK.Hecke
