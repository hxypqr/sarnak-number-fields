module

public import SarnakK.RowSignMixed
public import SarnakK.RowSignZero

/-!
# Detecting one real component of a complex cube average
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Constants in the elementary two-term inequality at order n+1. -/
def cubeSplitCost : ℕ → ℝ
  | 0 => 2
  | n+1 => 2 * cubeSplitCost n ^ 2

theorem cubeSplitCost_pos (n : ℕ) : 0 < cubeSplitCost n := by
  induction n <;> rw [cubeSplitCost] <;> positivity

theorem gowersPower_add_bound (n : ℕ) (f g : G → ℂ) :
    gowersPower n (f+g) ≤ cubeSplitCost n * (gowersPower n f + gowersPower n g) := by
  induction n generalizing f g with
  | zero =>
    simp only [gowersPower,Pi.add_apply,Finset.expect_add_distrib,cubeSplitCost]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith only [sq_nonneg (‖𝔼 x, f x‖ - ‖𝔼 x, g x‖)]
  | succ n ih =>
    have hC := cubeSplitCost_pos n
    have h (k : G) :
        gowersPower n (multiplicativeDiff (f+g) k) ≤ cubeSplitCost n ^ 2 *
          ((gowersPower n (multiplicativeDiff f k) + gowersPower n (multiplicativeDiff g k)) +
            (gowersPower n (crossDiff f g k) + gowersPower n (crossDiff g f k))) := by
      have he : multiplicativeDiff (f+g) k =
          (multiplicativeDiff f k + multiplicativeDiff g k) +
            (crossDiff f g k + crossDiff g f k) := by
        funext x
        simp only [multiplicativeDiff,crossDiff,Pi.add_apply,map_add]
        ring
      rw [he,sq,mul_assoc,mul_add (cubeSplitCost n)
        (_ + _) (_ + _)]
      exact (ih _ _).trans (mul_le_mul_of_nonneg_left (add_le_add (ih _ _) (ih _ _)) hC.le)
    conv_lhs => rw [gowersPower]
    refine (Finset.expect_le_expect fun k _ => h k).trans ?_
    rw [← Finset.mul_expect,Finset.expect_add_distrib,Finset.expect_add_distrib,
      Finset.expect_add_distrib,cubeSplitCost,mul_comm 2,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have h₁ := crossDiff_power n f g
    have h₂ := crossDiff_power n g f
    simp only [gowersPower] at h₁ h₂ ⊢
    linarith only [h₁,h₂]

theorem gowersPower_parts (n : ℕ) (f : G → ℂ) :
    gowersPower n f ≤ cubeSplitCost n *
      (gowersPower n (fun x => ((f x).re : ℂ)) +
       gowersPower n (fun x => ((f x).im : ℂ))) := by
  have he : (fun x => ((f x).re : ℂ)) + (fun x => Complex.I * ((f x).im : ℂ)) = f := by
    funext x
    rw [Pi.add_apply,mul_comm,Complex.re_add_im]
  have h := gowersPower_add_bound n (fun x => ((f x).re : ℂ))
    (fun x => Complex.I * ((f x).im : ℂ))
  rwa [he,gowersPower_unit_mul n _ Complex.norm_I] at h

variable {A : Type} [AddCommGroup A] {B : Finset A} {ρ : A →+ G}

theorem complexBoxUniformity_parts (hB : PreservesDiff B ρ) (n : ℕ) (f : A → ℂ) :
    complexBoxUniformity B (n+1) f ^ (2^(n+1) : ℕ) ≤ cubeSplitCost n *
      (boxUniformity B (n+1) (fun x => (f x).re) ^ (2^(n+1) : ℕ) +
       boxUniformity B (n+1) (fun x => (f x).im) ^ (2^(n+1) : ℕ)) := by
  let F := extendZero B ρ f
  have hr : (fun y => ((F y).re : ℂ)) = extendZero B ρ (fun x => ((f x).re : ℂ)) := by
    funext y
    by_cases h : ∃ x ∈ B, ρ x = y <;> simp [F,extendZero,h]
  have hi : (fun y => ((F y).im : ℂ)) = extendZero B ρ (fun x => ((f x).im : ℂ)) := by
    funext y
    by_cases h : ∃ x ∈ B, ρ x = y <;> simp [F,extendZero,h]
  have h := gowersPower_parts n F
  rw [hr,hi] at h
  unfold F at h
  rw [complexPower_extendZero hB,gowersPower_extendZero_eq hB n (fun x => (f x).re),
    gowersPower_extendZero_eq hB n (fun x => (f x).im),← add_div,← mul_div_assoc,
    div_le_div_iff_of_pos_right (by positivity)] at h
  rw [complexBoxUniformity_pow hB,boxUniformity_pow B (Nat.succ_pos _),
    boxUniformity_pow B (Nat.succ_pos _),← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (by positivity)

end SarnakK
