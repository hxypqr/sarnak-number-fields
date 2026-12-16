module

public import SarnakK.HeckeBridgeJetRecurrence
public import SarnakK.TimedBoxMass

/-! # Removing a common denominator on a long string of multiples -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Transport
open NumberField Filter Interpolation Malcev Hecke OrdinaryLaw
open scoped Classical BigOperators

namespace Recurrence
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

def Near (x ε : ℝ) : Prop := ∃ n : ℤ, |x-n| ≤ ε

namespace Near
variable {x y ε η : ℝ}

theorem mono (h : Near x ε) (hle : ε ≤ η) : Near x η := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,hz.trans hle⟩

theorem sub (h : Near x ε) (h' : Near y η) : Near (x-y) (ε+η) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := h'
  refine ⟨m-n,?_⟩
  rw [Int.cast_sub,show x-y-((m:ℝ)-n) = (x-m)-(y-n) by ring]
  exact (abs_sub _ _).trans (add_le_add hm hn)

theorem nat (h : Near x ε) (n : ℕ) : Near ((n:ℝ)*x) (n*ε) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨n*z,?_⟩
  rw [Int.cast_mul,Int.cast_natCast,← mul_sub,abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)

theorem factorial {d m : ℕ} (hd : 0 < d) (hm : d ≤ m)
    (h : Near ((d:ℝ)*x) ε) : Near ((m.factorial:ℝ)*x) (m.factorial*ε) := by
  obtain ⟨n,hn⟩ := Nat.dvd_factorial hd hm
  have hε := (abs_nonneg _).trans h.choose_spec
  rw [hn,mul_comm d,Nat.cast_mul,mul_assoc]
  exact (h.nat n).mono (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_mul_of_pos_right n hd) hε)

private theorem close_eq {n m : ℤ} (h : |(n:ℝ)-m| < 1) : n = m := by
  have h' : |n-m| < 1 := by exact_mod_cast h
  rcases abs_lt.mp h' with ⟨h₀,h₁⟩
  omega

/-- Consecutive good multiples have the same integer increments once
the common error is below one third. -/
theorem multiples {L : ℕ} (hL : 0 < L) (hε : 3*ε < 1)
    (h : ∀ n : ℕ, n ≤ L → Near (n*x) ε) :
    ∃ z : ℤ, (L:ℝ)*|x-z| ≤ ε := by
  choose a ha using h
  let z := a 1 hL
  have hz : |x-z| ≤ ε := by simpa [z] using ha 1 hL
  have hnice (n : ℕ) (hn : n ≤ L) : |(n:ℝ)*(x-z)| ≤ ε := by
    induction n with
    | zero => simpa using ((abs_nonneg _).trans (ha 0 hn))
    | succ n ih =>
      have ha' := ha (n+1) hn
      have hd := ih (Nat.le_of_succ_le hn)
      have he : a (n+1) hn = ((n:ℤ)+1)*z := by
        apply close_eq
        rw [Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast]
        rw [Nat.cast_add,Nat.cast_one] at ha'
        rw [abs_lt]
        rcases abs_le.mp ha' with ⟨ha₁,ha₂⟩
        rcases abs_le.mp hd with ⟨hd₁,hd₂⟩
        rcases abs_le.mp hz with ⟨hz₁,hz₂⟩
        constructor <;> linarith
      rw [he, Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast,
        Nat.cast_add,Nat.cast_one,← mul_sub] at ha'
      simpa using ha'
  exact ⟨z,by simpa [abs_mul] using hnice L le_rfl⟩

end Near

end Recurrence
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport