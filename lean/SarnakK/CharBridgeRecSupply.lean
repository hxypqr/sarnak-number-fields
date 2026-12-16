module

public import SarnakK.CharBridgeRecBall

/-! # A common threshold for all the homogeneous layers -/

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

open PrimeClasses

theorem kai_up_to (hk : QuantitativeKai e) (s : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ i : ℕ in atTop, ∀ R : ℝ, 2^i ≤ R →
      ∀ E ⊆ centredBox e R, ∀ l : ℝ, 0 ≤ l → (∀ x ∈ E, l ≤ principalMangoldt x) →
      ∀ j : ℕ, 0 < j → j ≤ s → score (centredBox e R) E l (j+1) ≤ C := by
  induction s with
  | zero =>
    refine ⟨1,Nat.one_pos,Eventually.of_forall ?_⟩
    intro _ _ _ _ _ _ _ _ _ _ _
    omega
  | succ s ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨D,hD,h'⟩ := kai_score hk (s+2) (by omega)
    refine ⟨max C D,lt_max_of_lt_left hC,?_⟩
    filter_upwards [h,h'] with i hi hi'
    intro R hR E hE l hl he j hj hs
    rcases Nat.eq_or_lt_of_le hs with rfl|hlt
    · exact (hi' R hR E hE l hl he).trans (Nat.cast_le.mpr (le_max_right _ _))
    exact (hi R hR E hE l hl he j hj (Nat.le_of_lt_succ hlt)).trans
      (Nat.cast_le.mpr (le_max_left _ _))

def multiplicity (K : Type) [Field K] [NumberField K] (c C s U : ℕ) :=
  (8*(2*c+1)^(Module.finrank ℚ K)*U)^(2^(s+1)) * C

theorem direction_supply (hk : QuantitativeKai e) (A : BallSupply K) (s : ℕ) :
    ∃ c C : ℕ, 0 < c ∧ 0 < C ∧ ∀ᶠ i : ℕ in atTop,
      ∀ {E : Finset (𝓞 K)}, E ⊆ A.T (2^i) →
      ∀ {T U : ℕ}, 0 < T → T ≤ U → (T:ℝ)⁻¹ < ratio K i * E.card →
      ∀ j, 0 < j → j ≤ s →
        Many (centredBox e ((c*2^i:ℕ):ℝ)) j (multiplicity K c C s U) (Contains E) := by
  obtain ⟨c,hc,hbox⟩ := ample_box A e
  obtain ⟨C,hC,hkai⟩ := kai_up_to hk s
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [hbox,hkai,eventually_ge_atTop 2] with i hi h hi'
  intro E he T U hT hU hE j hj hs
  let l := ((i:ℝ)+1)/8
  let R := ((c*2^i:ℕ):ℝ)
  have hR : (2:ℝ)^i ≤ R := by unfold R; exact_mod_cast Nat.le_mul_of_pos_left (2^i) hc
  have hm := h R hR E (he.trans hi.1) l (by unfold l; positivity)
    (fun x hx => ball_mangoldt hi' (he hx)) j hj hs
  have hB : (centredBox e R).Nonempty := by
    apply Finset.card_pos.mp
    rw [centredBox_card]
    positivity
  have hd := many_directions hB
    (fun x hx y hy => hi.2 x (he hx) y (he hy))
    (by unfold l; positivity : 0 ≤ l) (density_transfer (e := e) hT hE c) hm
  refine le_trans hd (Nat.mul_le_mul_right _ ?_)
  unfold multiplicity
  exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hU) _).trans
    (Nat.pow_le_pow_right (by have := hT.trans_le hU; positivity)
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hs))))

end Recurrence
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport