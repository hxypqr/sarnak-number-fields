module

public import SarnakK.MixedKKaiFull
public import SarnakK.MixedKKaiMoving
public import SarnakK.KaiKBallLog

/-!
# One basis and one cutoff suffice

Assume only the Gowers saving on full boxes in one fixed integral basis,
for a single choice of cutoff. Both the uniform prime-ball estimate and
the CRT cube counts for every other integral basis follow.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


theorem CramerSaving.scaled_ambient {b : Coordinates K} (h : CramerSaving b)
    {c : ℕ} (hc : 0 < c) (r : ℕ) (hr : 1 ≤ r) (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, boxUniformity (centredBox b (↑(c*N):ℝ)) r
      (fun x => principalMangoldt x - primeModel K (cutoff (c*N)) x) ≤
        (Real.log (N:ℝ)^A)⁻¹ := by
  obtain ⟨C,hC,hU⟩ := h r hr (A+2) (by omega)
  filter_upwards [(scaled_tendsto hc).eventually hU,eventually_gt_atTop 0,
    logN_tendsto.eventually (eventually_ge_atTop C),
    logN_tendsto.eventually (eventually_ge_atTop 1)] with N h' hN h₁ h₂
  have hL : Real.log (N:ℝ) ≤ Real.log (↑(c*N):ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_left N hc)
  have hl := zero_lt_one.trans_le h₂
  refine h'.trans ((div_le_div_of_nonneg_left hC.le
    (pow_pos hl _) (pow_le_pow_left₀ hl.le hL _)).trans ?_)
  rw [pow_add,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left (h₁.trans (le_self_pow₀ h₂ (by decide))) (pow_nonneg hl.le _)

theorem CramerSaving.quantitative_all {b : Coordinates K} (h : CramerSaving b)
    (e : Coordinates K) : QuantitativeKai e := by
  obtain ⟨c,hc,hencl⟩ := convex_enclosure e b
  have hbox := transport_box e b hc (fun N => (hencl N).1)
    (fun N => cutoff (c*N)) (scaled_le hc) (h.scaled_ambient hc)
  obtain ⟨k,hk⟩ := primeModel_polylog K
  refine BoxSaving.quantitative e hbox (scaled_counts hc e) (max 2 k) ?_
  filter_upwards [principal_polylog e,hk,scaled_le hc,logN_tendsto.eventually
    (eventually_ge_atTop 1)] with N h₁ h₂ h₃ h₄ x hx
  exact ⟨(h₁ x hx).trans (pow_le_pow_right₀ h₄ (le_max_left _ _)),
    (h₂ _ h₃ x).trans (pow_le_pow_right₀ h₄ (le_max_right _ _))⟩

/-- Specialized analytic input in a single basis. -/
def OneBox (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ b : Coordinates K, CramerSaving b

theorem OneBox.quantitative (h : OneBox K) (e : Coordinates K) : QuantitativeKai e := by
  obtain ⟨_,hb⟩ := h
  exact hb.quantitative_all e

theorem OneBox.ball_log (h : OneBox K) : UniformBallLog K := by
  obtain ⟨_,hb⟩ := h
  exact hb.ball_log

end SarnakK.PrimeClasses.Kai
