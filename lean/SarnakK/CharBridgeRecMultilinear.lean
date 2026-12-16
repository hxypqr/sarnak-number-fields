module

public import SarnakK.CharBridgeRecLinear
public import SarnakK.CharBridgeRecFibres

/-! # Dense multilinear phases recover their true accuracy -/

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

variable {Q R T j : ℕ} {ε : ℝ}

theorem multilinear_hit (hQ : 0 < Q) (hR : cost Q ≤ R)
    (hε : 0 ≤ ε) (hsmall : 6 * (Q.factorial:ℝ) * ε < 1)
    (hT : 2^dK * 2^j * T ≤ Q)
    (M : MultilinearMap ℤ (fun _ : Fin j => 𝓞 K) ℝ)
    (h : Many (centredBox e R) j T (fun z => Near (M z) ε))
    (v : Fin j → 𝓞 K) (hv : ∀ r i, (e (v r) i).natAbs ≤ 1) :
    Near ((Q.factorial:ℝ)^j * M v) ((cost Q:ℝ)^j * ε / (R:ℝ)^j) := by
  induction j generalizing T ε with
  | zero => simpa only [pow_zero,one_mul,div_one] using h.zero v
  | succ j ih =>
    let B := centredBox e R
    have hb : B.Nonempty := Finset.card_pos.mp (by unfold B; rw [centredBox_card]; positivity)
    let ε' := (cost Q:ℝ) * ε / R
    let M' := Q.factorial • M.curryLeft (v 0)
    have h' : Many B j (2*T) (fun y => Near (M' y) ε') := by
      apply (h.fibres hb).mono
      intro y hy
      let F : 𝓞 K →+ ℝ :=
        { toFun := fun x => (M.curryLeft x) y
          map_zero' := by simp
          map_add' := fun x z => by simp }
      have hs : 2^dK * B.card ≤ Q * (fibre B (fun z => Near (M z) ε) y).card := by
        refine (Nat.mul_le_mul_left _ hy).trans ?_
        rw [← mul_assoc]
        apply Nat.mul_le_mul_right
        refine le_trans ?_ hT
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero j) _))
      change Near ((Q.factorial • M.curryLeft (v 0)) y) _
      rw [smul_apply,nsmul_eq_mul]
      exact linear_hit hQ hR hsmall (Finset.filter_subset _ _) hs (hv 0) F
        (fun x hx => (Finset.mem_filter.mp hx).2)
    have hp := hQ.trans_le (cost_ge.trans hR)
    have he : ε' ≤ ε := by
      refine (div_le_iff₀ (by positivity : 0 < (R:ℝ))).mpr ?_
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hR) hε
    have ht : 2^dK * 2^j * (2*T) ≤ Q := by
      rw [← mul_assoc, mul_assoc (2^dK),← pow_succ]
      exact hT
    have hi := ih (T := 2*T) (ε := ε') (by unfold ε'; positivity)
      ((mul_le_mul_of_nonneg_left he (by positivity)).trans_lt hsmall) ht M' h'
      (Fin.tail v) (fun r => hv r.succ)
    unfold M' ε' at hi
    rw [smul_apply,nsmul_eq_mul,MultilinearMap.curryLeft_apply,
      Fin.cons_self_tail,← mul_assoc,← pow_succ] at hi
    convert hi using 1
    rw [pow_succ,pow_succ (R:ℝ)]
    ring

end Recurrence
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport