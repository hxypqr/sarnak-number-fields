module

public import SarnakK.PlaneKWPair

/-!
# Large differences at multiples of any prescribed short step
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph.Weyl
open NumberField OrdinaryLaw Filter Horizontal SimLift MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "dK" => Module.finrank ℚ K

variable {L D h : ℕ}

theorem pair_budget (hd : 4 ≤ D) :
    (((D^4:ℕ):ℝ))⁻¹ + (((D^4:ℕ):ℝ))⁻¹ ≤ (1/(2*(D:ℝ)))^2 := by
  have hd' : (4:ℝ) ≤ D := by exact_mod_cast hd
  have h₀ : 0 < (D:ℝ) := by linarith
  rw [Nat.cast_pow]
  field_simp
  nlinarith

theorem step_budget {k r : ℕ} (hd : 4 ≤ D) (hk : k ≤ D) (hl : 0 < L)
    (hr : r*D^4 ≤ L) :
    2*k*r/(L:ℝ) ≤ 1/(2*(D:ℝ)) := by
  have hd' : (4:ℝ) ≤ D := by exact_mod_cast hd
  have h₀ : 0 < (D:ℝ) := by linarith
  have h₁ : (k:ℝ) ≤ D := by exact_mod_cast hk
  have h₂ : 4*(k:ℝ)*D ≤ (D:ℝ)^4 := by
    calc
      _ ≤ (D:ℝ)*D*D := by gcongr
      _ = (D:ℝ)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ = r*(4*(k:ℝ)*D) := by ring
    _ ≤ r*(D:ℝ)^4 := by gcongr
    _ ≤ _ := by exact_mod_cast hr

theorem correlate (e : Coordinates K) (i : J) (hl : 0 < L) (hd : 4 ≤ D) (hk : dK ≤ D)
    {f : 𝓞 K → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (hb : (D:ℝ)⁻¹ < ‖mean e L f‖) (hstep : h*D^8 ≤ L) :
    ∃ a < D^4, ∃ b < a, (((D^4:ℕ):ℝ))⁻¹ < ‖mean e L (fun x =>
      f (x+offset e i (a*h)) * conj (f (x+offset e i (b*h))))‖ := by
  have hd' : 0 < D := by omega
  have hM : 0 < D^4 := by positivity
  have h₀ : (Finset.range (D^4)).Nonempty := ⟨0,Finset.mem_range.mpr hM⟩
  let F := fun a x => f (x+offset e i (a*h))
  have h₁ (a) (ha : a ∈ Finset.range (D^4)) :
      ‖mean e L (F a) - mean e L f‖ ≤ 1/(2*(D:ℝ)) := by
    have hu : a*h*D^4 ≤ L := by
      refine le_trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right h (Finset.mem_range.mp ha).le)) ?_
      rw [mul_comm _ h,mul_assoc,← pow_add]
      exact hstep
    have ha' := (Nat.le_mul_of_pos_right _ hM).trans hu
    exact (mean_shift e hl ha' hf i).trans (step_budget hd hk hl hu)
  refine find_pair (S:=cube e L) (Finset.card_pos.mp (by rw [card_cube]; positivity))
    hM F (fun _ _ => hf _) (by positivity) (by positivity) (pair_budget hd) ?_
  have h₂ : ‖(𝔼 a ∈ Finset.range (D^4), mean e L (F a)) - mean e L f‖ ≤
      1/(2*(D:ℝ)) := by
    rw [← Finset.expect_const h₀ (mean e L f),← Finset.expect_sub_distrib]
    exact (norm_avg_le _ _).trans (Finset.expect_le h₀ h₁)
  rw [norm_sub_rev] at h₂
  have h₃ := (norm_sub_norm_le (mean e L f)
    (𝔼 a ∈ Finset.range (D^4), mean e L (F a))).trans h₂
  have he : (D:ℝ)⁻¹ = 1/(2*(D:ℝ)) + 1/(2*(D:ℝ)) := by field_simp; ring
  change 1/(2*(D:ℝ)) < ‖𝔼 a ∈ Finset.range (D^4), mean e L (F a)‖
  linarith

end SarnakK.PrimeTransfer.MarkGraph.Weyl
