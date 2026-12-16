module

public import SarnakK.MixedKKaiWord

/-!
# The complete-box Gowers estimate from the prime nilsequence estimate

The inverse theorem is applied to a single real interval word. The
zero-free hypothesis excludes the exceptional branch before the
nilsequence bound is applied.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open Hecke Hecke.CoordinateInverse
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


theorem PrimeNil.high {e : Coordinates K} (h : PrimeNil e) (hK : Hypothesis K)
    (hi : NilsequenceInverse) {s : ℕ} (hs : 0 < s) (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, boxUniformity (centredBox e N) (s+1) (remainder N) ≤
      (Real.log (N:ℝ)^A)⁻¹ := by
  obtain ⟨c,T,hI⟩ := hi s hs
  obtain ⟨ρ,C,hρ,_,hc⟩ := h s hs T
  obtain ⟨k,hk⟩ := remainder_size e (by decide : 0 < 1)
  filter_upwards [hc,no_exception hK C,hk,logN_tendsto.eventually (eventually_ge_atTop 1),
    lie_half_room c (A+k+1) (by omega) hρ,code_large e (Nat.succ_pos s) A k]
    with N hnil hn hM hl hδ hcode
  by_contra! hu
  rw [one_mul] at hM
  let J := Real.log (N:ℝ)^k
  have hJ : 1 ≤ J := one_le_pow₀ hl
  have hf := code_bounded e N (zero_lt_one.trans_le hJ) hM
  have hpos : 0 < codeLength K (extent N) := (centered_code_size e N).1.trans_le
    (centered_code_size e N).2
  have hcorr := InverseAt.interval hI hδ.1 hδ.2.1 hpos _ hf (hcode _ hu.le)
  exact (hnil hn).no_correlation hJ hδ.2.2.1 hδ.2.2.2 hcorr

theorem PrimeNil.cramer {e : Coordinates K} (h : PrimeNil e) (hK : Hypothesis K)
    (hi : NilsequenceInverse) : CramerSaving e := by
  intro r hr A _
  obtain _|s := r
  · omega
  by_cases hs : s = 0
  · subst s
    obtain ⟨W,hW,h₀⟩ := order_one e
    refine ⟨W,hW,?_⟩
    filter_upwards [h₀,h.high hK hi (by decide : 0 < 1) A] with N h₁ h₂
    rw [div_eq_mul_inv]
    exact (h₁ (remainder N)).trans (mul_le_mul_of_nonneg_left h₂ hW.le)
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [h.high hK hi (Nat.pos_of_ne_zero hs) A] with N hN
  rw [one_div]
  exact hN

theorem PrimeNil.oneBox {e : Coordinates K} (h : PrimeNil e) (hK : Hypothesis K)
    (hi : NilsequenceInverse) : OneBox K := ⟨e,h.cramer hK hi⟩

end SarnakK.PrimeClasses.Kai
