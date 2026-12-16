module

public import SarnakK.CornerOrder

/-!
# Integer rounding and continuation on a punctured Boolean cube
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open Finset NumberField DifferenceLaw
open scoped Classical BigOperators

variable {n k l : ℕ} {f g : Bits n → ℝ}

def bottomBit (n : ℕ) : Bits n := fun _ => false

@[simp] theorem attach_bottom (n : ℕ) :
    attachBit false (bottomBit n) = bottomBit (n+1) := by
  funext i
  cases i using Fin.cases <;> simp [bottomBit]

theorem attach_ne_bottom (b : Bits n) : attachBit true b ≠ bottomBit (n+1) := by
  intro h
  simpa [bottomBit] using congrFun h 0

theorem bottom_tail {b : Bits n} (h : b ≠ bottomBit n) :
    attachBit false b ≠ bottomBit (n+1) := by
  intro he
  apply h
  funext i
  simpa [bottomBit] using congrFun he i.succ

theorem BitOrder.rounding (hf : BitOrder k f) {z : Bits n → ℤ} {ε : ℝ}
    (hε : 0 ≤ ε) (hs : 2^n * ε < 1) (hz : ∀ b, |(z b:ℝ) - f b| ≤ ε) :
    BitOrder k (fun b => (z b:ℝ)) := by
  induction n generalizing k ε with
  | zero =>
    cases k with
    | zero =>
      rw [BitOrder] at hf ⊢
      intro b
      have hb := hz b
      rw [hf b,sub_zero] at hb
      simp only [pow_zero,one_mul] at hs
      have hi : |z b| < (1:ℤ) := by exact_mod_cast hb.trans_lt hs
      have := abs_lt.mp hi
      exact_mod_cast (show z b = 0 by omega)
    | succ k => simp [BitOrder]
  | succ n ih =>
    rw [pow_succ,mul_assoc] at hs
    have ht : (2:ℝ)^n * ε < 1 := lt_of_le_of_lt (by gcongr; linarith) hs
    cases k with
    | zero =>
      rw [BitOrder] at hf ⊢
      intro b
      have hb := hz b
      rw [hf b,sub_zero] at hb
      have hl : ε < 1 := lt_of_le_of_lt (le_mul_of_one_le_left hε
        (one_le_pow₀ (by norm_num))) ht
      have hi : |z b| < (1:ℤ) := by exact_mod_cast hb.trans_lt hl
      have := abs_lt.mp hi
      exact_mod_cast (show z b = 0 by omega)
    | succ k =>
      rw [BitOrder] at hf ⊢
      refine ⟨fun a => ih (hf.1 a) (z := fun b => z (attachBit a b)) hε ht
        (fun b => hz _),?_⟩
      let w (b : Bits n) := z (attachBit true b) - z (attachBit false b)
      have he : bitDiff (fun b => (z b:ℝ)) = fun b => (w b:ℝ) := by
        funext b; simp [w,bitDiff]
      rw [he]
      refine ih hf.2 (by positivity) hs ?_
      intro b
      simp only [w,Int.cast_sub,bitDiff]
      have h₁ := abs_le.mp (hz (attachBit true b))
      have h₂ := abs_le.mp (hz (attachBit false b))
      rw [abs_le]
      constructor <;> linarith

theorem BitOrder.predict (hf : BitOrder k f) (hk : k ≤ n) {z : Bits n → ℤ} {ε : ℝ}
    (hε : 0 ≤ ε) (hz : ∀ b, b ≠ bottomBit n → |(z b:ℝ) - f b| ≤ ε) :
    ∃ v : ℤ, |(v:ℝ) - f (bottomBit n)| ≤ 3^n * ε := by
  induction k generalizing n ε with
  | zero =>
    rw [BitOrder] at hf
    refine ⟨0,?_⟩
    rw [hf]
    simpa using (show (0:ℝ) ≤ 3^n * ε by positivity)
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [BitOrder] at hf
      let w (b : Bits n) := z (attachBit true b) - z (attachBit false b)
      have hw (b : Bits n) (hb : b ≠ bottomBit n) :
          |(w b:ℝ) - bitDiff f b| ≤ 2*ε := by
        simp only [w,Int.cast_sub,bitDiff]
        have h₁ := abs_le.mp (hz _ (attach_ne_bottom b))
        have h₂ := abs_le.mp (hz _ (bottom_tail hb))
        rw [abs_le]
        constructor <;> linarith
      obtain ⟨v,hv⟩ := ih hf.2 (by omega) (by positivity) hw
      refine ⟨z (attachBit true (bottomBit n)) - v,?_⟩
      have hb := abs_le.mp (hz _ (attach_ne_bottom (bottomBit n)))
      rw [bitDiff,attach_bottom,abs_le] at hv
      rw [Int.cast_sub,pow_succ,abs_le]
      have h₃ : ε ≤ (3:ℝ)^n * ε := le_mul_of_one_le_left hε (one_le_pow₀ (by norm_num))
      constructor <;> linarith

end SarnakK.Malcev
