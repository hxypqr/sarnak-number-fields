module

public import SarnakK.PlaneKWStep

/-!
# The inverse theorem for the top homogeneous layer
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph.Weyl
open NumberField OrdinaryLaw Filter Horizontal SimLift MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "dK" => Module.finrank ℚ K

variable {s D p L : ℕ} {e : Coordinates K}

theorem amplification_price (hd : 4 ≤ D) (hl : D^(3*p+10) ≤ L) (hs : 0 < s) :
    ((D^p:ℕ):ℝ)*(2*((D^p:ℕ):ℝ)^2) + ((D^p:ℕ):ℝ)^2 < (L:ℝ)^s := by
  have hD : (4:ℝ) ≤ D := by exact_mod_cast hd
  have hd' : 1 ≤ (D:ℝ) := by linarith
  have hl' : (D:ℝ)^(3*p+10) ≤ L := by exact_mod_cast hl
  have hL := (one_le_pow₀ hd').trans hl'
  have h₁ : 1 ≤ (D:ℝ)^p := one_le_pow₀ hd'
  rw [Nat.cast_pow]
  calc
    _ ≤ 3*((D:ℝ)^p)^3 := by nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ((D:ℝ)^p))]
    _ < (D:ℝ)*((D:ℝ)^p)^3 :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = (D:ℝ)^(3*p+1) := by rw [pow_succ' (D:ℝ) (3*p),Nat.mul_comm 3,pow_mul]
    _ ≤ (D:ℝ)^(3*p+10) := pow_le_pow_right₀ hd' (by omega)
    _ ≤ (L:ℝ)^s := hl'.trans (le_self_pow₀ hL hs.ne')

theorem amplification_side (hd : 4 ≤ D) (hl : D^8 ≤ L) :
    0 < L/D^8 ∧ L ≤ (L/D^8)*D^9 := by
  have hD : 0 < D := by omega
  have hh := Nat.div_pos hl (by positivity)
  refine ⟨hh,?_⟩
  calc
    _ = L%D^8 + D^8*(L/D^8) := (Nat.mod_add_div L (D^8)).symm
    _ ≤ D^8*(L/D^8) + D^8*(L/D^8) := Nat.add_le_add_right
      ((Nat.mod_lt _ (by positivity)).le.trans (Nat.le_mul_of_pos_right _ hh)) _
    _ = (L/D^8)*(D^8*2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by rw [pow_succ D 8]; exact Nat.mul_le_mul_left _ (by omega))

theorem higher_top (hs : 0 < s) (h : Estimate e s) : TopEstimate e (s+1) := by
  obtain ⟨p,hp⟩ := step_hits h
  refine ⟨3*p+10,?_⟩
  filter_upwards [hp,eventually_ge_atTop 4] with D hstep hd
  intro L P w hl hP hw hb m
  have hd' : 1 ≤ D := by omega
  have h₀ : D^8 ≤ L := (Nat.pow_le_pow_right hd' (by omega)).trans hl
  have hL : 0 < L := lt_of_lt_of_le (by positivity) h₀
  obtain ⟨hh,hside⟩ := amplification_side hd h₀
  have h' := hstep ((Nat.pow_le_pow_right hd' (by omega : p ≤ 3*p+10)).trans hl)
    hP hw hb m
  refine (hits_amplify (one_le_pow₀ hd') hL hh (one_le_pow₀ hd') hside
    (amplification_price hd hl hs) (fun j _ hj => h' j
      ((Nat.le_div_iff_mul_le (by positivity)).mp hj))).raise ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right hd' (by omega)

theorem top_of_estimate (h : Estimate e s) : TopEstimate e (s+1) := by
  rcases Nat.eq_zero_or_pos s with rfl|hs
  · exact linear_top e
  exact higher_top hs h

end SarnakK.PrimeTransfer.MarkGraph.Weyl
