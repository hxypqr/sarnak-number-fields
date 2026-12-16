module

public import SarnakK.CornerBits

/-!
# Strict degree of a real polynomial on a Boolean cube
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open Finset NumberField DifferenceLaw
open scoped Classical BigOperators

abbrev Bits (n : ℕ) := Fin n → Bool

def attachBit {n : ℕ} (a : Bool) (b : Bits n) : Bits (n+1) :=
  Fin.cons a b

@[simp] theorem attach_zero {n : ℕ} (a : Bool) (b : Bits n) : attachBit a b 0 = a := rfl

@[simp] theorem attach_succ {n : ℕ} (a : Bool) (b : Bits n) (i : Fin n) :
    attachBit a b i.succ = b i := by simp [attachBit]

def bitDiff {n : ℕ} (f : Bits (n+1) → ℝ) (b : Bits n) :=
  f (attachBit true b) - f (attachBit false b)

def BitOrder : {n : ℕ} → ℕ → (Bits n → ℝ) → Prop
  | _, 0, f => ∀ b, f b = 0
  | 0, _+1, _ => True
  | _+1, k+1, f => (∀ a, BitOrder (k+1) (fun b => f (attachBit a b))) ∧
      BitOrder k (bitDiff f)
termination_by n _ _ => n

variable {n k l : ℕ} {f g : Bits n → ℝ}

theorem BitOrder.zero (n k : ℕ) : BitOrder (n := n) k (fun _ => 0) := by
  induction n generalizing k with
  | zero => cases k <;> simp [BitOrder]
  | succ n ih =>
    cases k with
    | zero => simp [BitOrder]
    | succ k =>
      rw [BitOrder]
      exact ⟨fun _ => ih _,by unfold bitDiff; simpa using ih k⟩

theorem BitOrder.const (n : ℕ) (a : ℝ) : BitOrder (n := n) 1 (fun _ => a) := by
  induction n with
  | zero => simp [BitOrder]
  | succ n ih =>
    rw [BitOrder]
    exact ⟨fun _ => ih,by simp [BitOrder,bitDiff]⟩

theorem BitOrder.raise (h : BitOrder k f) (hl : k ≤ l) : BitOrder l f := by
  induction n generalizing k l with
  | zero =>
    cases l with
    | zero => obtain rfl := Nat.eq_zero_of_le_zero hl; exact h
    | succ l => simp [BitOrder]
  | succ n ih =>
    cases k with
    | zero =>
      rw [BitOrder] at h
      rw [show f = fun _ => 0 from funext h]
      exact BitOrder.zero _ _
    | succ k =>
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      rw [BitOrder] at h ⊢
      exact ⟨fun a => ih (h.1 a) hl, ih h.2 (by omega)⟩

theorem BitOrder.add (hf : BitOrder k f) (hg : BitOrder k g) :
    BitOrder k (fun b => f b + g b) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [BitOrder] at hf hg ⊢
    simp [hf,hg]
  | succ n ih =>
    cases k with
    | zero => simp [BitOrder] at hf hg; simp [BitOrder,hf,hg]
    | succ k =>
      rw [BitOrder] at hf hg ⊢
      refine ⟨fun a => ih (hf.1 a) (hg.1 a),?_⟩
      rw [show bitDiff (fun b => f b+g b) = fun b => bitDiff f b+bitDiff g b by
        funext b; unfold bitDiff; ring]
      exact ih hf.2 hg.2

theorem BitOrder.sub (hf : BitOrder k f) (hg : BitOrder k g) :
    BitOrder k (fun b => f b - g b) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [BitOrder] at hf hg ⊢
    simp [hf,hg]
  | succ n ih =>
    cases k with
    | zero => simp [BitOrder] at hf hg; simp [BitOrder,hf,hg]
    | succ k =>
      rw [BitOrder] at hf hg ⊢
      refine ⟨fun a => ih (hf.1 a) (hg.1 a),?_⟩
      rw [show bitDiff (fun b => f b-g b) = fun b => bitDiff f b-bitDiff g b by
        funext b; unfold bitDiff; ring]
      exact ih hf.2 hg.2

theorem BitOrder.mul (hf : BitOrder k f) (hg : BitOrder l g) :
    BitOrder (k+l) (fun b => f b * g b) := by
  induction n generalizing k l with
  | zero =>
    by_cases he : k+l = 0
    · obtain rfl : k = 0 := by omega
      rw [BitOrder] at hf
      simp only [hf,zero_mul]
      exact BitOrder.zero _ _
    · obtain ⟨u,h⟩ := Nat.exists_eq_succ_of_ne_zero he
      rw [h,BitOrder]
      trivial
  | succ n ih =>
    cases k with
    | zero => rw [BitOrder] at hf; simp only [hf,zero_mul]; exact BitOrder.zero _ _
    | succ k =>
      cases l with
      | zero => rw [BitOrder] at hg; simp only [hg,mul_zero]; exact BitOrder.zero _ _
      | succ l =>
        rw [BitOrder] at hf hg
        change BitOrder ((k+1+l)+1) _
        rw [BitOrder]
        refine ⟨fun a => ih (k := k+1) (l := l+1) (hf.1 a) (hg.1 a),?_⟩
        have h := ih hf.2 (hg.1 false)
        rw [show k+(l+1) = k+1+l by omega] at h
        rw [show bitDiff (fun b => f b*g b) =
          fun b => f (attachBit true b)*bitDiff g b+bitDiff f b*g (attachBit false b) by
          funext b; unfold bitDiff; ring]
        exact (ih (hf.1 true) hg.2).add h

end SarnakK.Malcev
