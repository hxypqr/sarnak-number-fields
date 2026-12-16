module

public import SarnakK.EdgeJointRich
public import SarnakK.SignBridgeGraphExtract

/-!
# Uniform joint estimates throughout a marked window
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open MeasureTheory NumberField NumberField.mixedEmbedding CompactFourier Frequency Hecke
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


open MarkGraph OrdinaryLaw Filter Malcev
local notation "V" => mixedEmbedding.mixedSpace K

theorem joint_window {P : BallSupply K} {L c C : ℝ}
    (hw : UniformJoint P L c C) (a b B J : ℕ) (hb : 32 ≤ b)
    (β R : ℝ) (N : ℕ) (hN : c*R < N) :
    ∃ α γ : ℝ, 0 < α ∧ 0 < γ ∧ ∀ j : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X → 0 < R →
      ∀ {Z : Finset (𝓞 K)} {F : ↥Z → 𝓞 K → ℂ}
        {E : SimLift.Arcs Z (P.T (2^u))} {C' θ : ℝ},
        Rich Z (P.T (2^u)) E F (enlargement β*H) (2^u) N L X R C' θ →
        Joint E (α*(X/((enlargement β*H : ℕ):ℝ))^dK) C
          (γ*(X/((enlargement β*H : ℕ):ℝ))^dK) (2*primeError (2^u)) (X^j) := by
  by_cases hR : 0 < R
  · obtain ⟨α,γ,k,hα,hγ,hk,hh⟩ := hw R hR
    refine ⟨α,γ,hα,hγ,fun j => ?_⟩
    filter_upwards [hh j,log_room 1 B,log_room (8*k*enlargement β) J,
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hx hQ hH hl
    intro i u H w _ Z F E C' θ h
    have hh : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) w.side_lower
    have hu : (2:ℝ)^u ≤ X := by
      simpa only [one_mul] using (le_div_iff₀ (by positivity : 0 < (2:ℝ)^u)).mp
        (hQ _ (by positivity) w.large_upper)
    apply hx (N:=N) (H:=enlargement β*H) (u:=u) _ _ _ _ hN h
    · exact_mod_cast (pow_le_pow_right₀ hl hb).trans w.large_lower
    · exact_mod_cast hu
    · exact Nat.mul_pos (enlargement_pos _) (Nat.cast_pos.mp hh)
    · rw [Nat.cast_mul,← mul_assoc]
      exact (le_div_iff₀ hh).mp (hH _ hh w.side_upper)
  exact ⟨1,1,one_pos,one_pos,fun _ => Eventually.of_forall fun _ _ _ _ _ hp => (hR hp).elim⟩

end SarnakK.PrimeTransfer.ArchPeriod
