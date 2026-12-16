module

public import SarnakK.HeckeBridgeScale
public import SarnakK.HeckeBridgeTarget

/-!
# Matching the number of jumps to a double-logarithmic terminal band

The radius is X divided by the first side. Both lower and upper bounds
for this radius are uniform over the entire iteration. In particular
the terminal estimate need only apply in the matched height range.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {D t m : ℕ} {Y : ℝ}

structure MatchedScale (K : Type) [Field K] [NumberField K] (D t : ℕ) (Y : ℝ) : Prop where
  lower : gridRadius K (D*t) ≤ Y
  upper : Y < gridRadius K ((D+1)*(t+1))

theorem MatchedScale.log (s : MatchedScale K D t Y) :
    ((Module.finrank ℚ K:ℝ)+1) * ((D*t:ℕ):ℝ) * Real.log 2 ≤ Real.log (Real.log Y) ∧
    Real.log (Real.log Y) <
      ((Module.finrank ℚ K:ℝ)+1) * (((D+1)*(t+1):ℕ):ℝ) * Real.log 2 :=
  gridScale_log s.lower s.upper

theorem MatchedScale.large {U : ℝ} (s : MatchedScale K D t Y) (hd : 1 ≤ D)
    (hu : U ≤ gridRadius K t) : U ≤ Y :=
  hu.trans ((gridRadius_mono K (Nat.le_mul_of_pos_left t hd)).trans s.lower)

theorem MatchedScale.center (s : MatchedScale K D t Y) {h : ℕ} (hh : 0 < h)
    (hh' : h ≤ t^16) (ht : (t:ℝ)^16 ≤ gridRadius K t) :
    gridRadius K (D*t) ≤ (h:ℝ)*Y ∧
      (h:ℝ)*Y < gridRadius K ((D+2)*(t+1)) := by
  have hy := (Real.exp_pos _).trans_le s.lower
  have hh₁ : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  refine ⟨s.lower.trans (le_mul_of_one_le_left hy.le hh₁),?_⟩
  have hr : t ≤ (D+1)*(t+1) :=
    (Nat.le_succ t).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos D))
  have hb := (show (h:ℝ) ≤ (t:ℝ)^16 by exact_mod_cast hh').trans
    (ht.trans (gridRadius_mono K hr))
  refine (mul_lt_mul_of_pos_left s.upper (zero_lt_one.trans_le hh₁)).trans_le ?_
  refine (mul_le_mul_of_nonneg_right hb (hy.trans s.upper).le).trans ?_
  rw [← sq]
  exact (gridRadius_sq K _).trans (gridRadius_mono K (by
    rw [show D+2 = D+1+1 by omega,add_mul (D+1),one_mul]; omega))

variable {p : ℕ → JumpLimits} {N T H : ℕ → ℕ} {X : ℕ → ℝ}

theorem IterationBudget.matched (budget : IterationBudget p N T)
    (K : Type) [Field K] [NumberField K] (hd : 1 ≤ D)
    (hH : Tendsto H atTop atTop) (hX : Tendsto X atTop atTop) :
    ∀ᶠ i in atTop, let t := gridIndex K D (X i)
      ∃ (m : ℕ) (h ℓ : ℕ → ℕ) (Y : ℝ), JumpSchedule K p N D m t (H i) (X i) h ℓ Y ∧
        MatchedScale K D t Y ∧ (∀ k ≤ m, T k ≤ t) ∧
        h m ≤ t^16 ∧ t^16 ≤ 2^16 * h m := by
  obtain ⟨H₀,t₀,h₀⟩ := budget.target K D
  have ht := (gridIndex_tendsto K D).comp hX
  filter_upwards [hH.eventually (eventually_ge_atTop H₀),ht.eventually (eventually_ge_atTop t₀),
    ht.eventually (gridRadius_slack K hd),hX.eventually (eventually_ge_atTop (gridRadius K 0))]
    with i hi ht' hsl hx
  let t := gridIndex K D (X i)
  have hR := gridRadius_mono K (Nat.le_mul_of_pos_left t hd)
  obtain ⟨m,h,ℓ,Y,s,hy,hT,h₁,h₂⟩ := h₀ (H i) t hi ht' (gridRadius K (D*t)) (X i) hR
    (hsl.trans (gridIndex_lower K hx))
  have hside : 1 ≤ (h 0:ℝ) := by
    obtain ⟨a,ha⟩ := s.dyadic 0
    rw [ha]
    exact_mod_cast (one_le_pow₀ (n := a) (by decide : 1 ≤ (2:ℕ)))
  exact ⟨m,h,ℓ,Y,s,⟨hy,(le_mul_of_one_le_left s.positive.le hside).trans_lt
    (s.center.trans_lt (gridIndex_upper K D _))⟩,hT,h₁,h₂⟩

end SarnakK.Hecke
