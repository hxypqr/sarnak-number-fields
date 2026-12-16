module

public import SarnakK.MarkWaveFactor

/-!
# Error and exceptional-set budgets for one kernel descent
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.LiftProblem.KernelClass
open NumberField Hecke
open scoped Classical BigOperators

variable {u v m : ℕ}

def childSize (u v : ℕ) := 8*u*(v+1)

theorem child_pos (hu : 0 < u) : 0 < childSize u v := by unfold childSize; positivity

theorem child_ge (hu : 0 < u) : v ≤ childSize u v :=
  (Nat.le_succ v).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hu))

theorem child_tower {f g : ℕ → ℕ} (hf : TowerBound f) (hg : TowerBound g) :
    TowerBound (fun n => childSize (f n) (g n)) :=
  ((TowerBound.const 8).mul hf).mul (hg.add (TowerBound.const 1))

theorem child_budget (hu : 0 < u) (hm : m ≤ v) :
    (childSize u v:ℝ)⁻¹ + m * (childSize u v:ℝ)⁻¹ ≤ ((8*u:ℕ):ℝ)⁻¹ := by
  have hh : 0 < ((8*u:ℕ):ℝ) := by positivity
  rw [← one_add_mul,childSize,Nat.cast_mul (8*u),Nat.cast_add,Nat.cast_one,
    mul_inv,← mul_assoc,mul_comm _ ((8*u:ℕ):ℝ)⁻¹,mul_assoc]
  apply mul_le_of_le_one_right (by positivity)
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  exact (add_comm _ _).le.trans (add_le_add_left (Nat.cast_le.mpr hm) _)

theorem share (hu : 0 < u) : 4 * ((8*u:ℕ):ℝ)⁻¹ ≤ (u:ℝ)⁻¹ := by
  push_cast
  field_simp
  norm_num

theorem child_error (hu : 0 < u) :
    (childSize u v:ℝ)⁻¹ + 3*((8*u:ℕ):ℝ)⁻¹ ≤ (u:ℝ)⁻¹ := by
  have h := child_budget (v := v) hu (Nat.zero_le v)
  rw [Nat.cast_zero,zero_mul,add_zero] at h
  linarith only [h,share hu]

theorem total_budget (hu : 0 < u) (hm : m ≤ v) {a : ℝ} (ha : a ≤ ((8*u:ℕ):ℝ)⁻¹) :
    a + ((childSize u v:ℝ)⁻¹ + m*(childSize u v:ℝ)⁻¹) ≤ (u:ℝ)⁻¹ := by
  have he : 0 ≤ ((8*u:ℕ):ℝ)⁻¹ := by positivity
  linarith only [ha,he,child_budget hu hm,share hu]

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)]
    {C : KernelClass e} {i h n D B L : ℕ} {p : LiftProblem (cubeClasses e P (2^i*h))}

def Factor.reduction (a : C.Factor i h p n (8*u) v L)
    (hp : C.holds p n u) (hu : 0 < u) (hw : WindowScale e P i h (8*u) D B L) :
    Reduction p (ratio K i) (u:ℝ)⁻¹ where
  quotient := a.quotient
  center := a.center
  count := a.count
  family := a.family
  smaller := a.smaller
  u := (childSize u v:ℝ)⁻¹
  ε := ((8*u:ℕ):ℝ)⁻¹
  u_pos := inv_pos.mpr (Nat.cast_pos.mpr (child_pos hu))
  ε_pos := by positivity
  error := child_error hu
  exceptional := a.exceptional
  budget := total_budget hu a.card a.budget
  factor d r hr F hF y hy h := a.factor d r hr F hF y hy
    (a.center.hit_of_resonant hw (C.controlled (C.mono hp (by omega))) (by positivity) a.lip hF h)

theorem Factor.compare (a : C.Factor i h p n (8*u) v L)
    (hp : C.holds p n u) (hu : 0 < u) (hw : WindowScale e P i h (8*u) D B L)
    (ih : ∀ q : LiftProblem (cubeClasses e P (2^i*h)), C.holds q n (childSize u v) →
      q.rank < p.rank → q.comparison (ratio K i) (childSize u v:ℝ)⁻¹) :
    p.comparison (ratio K i) (u:ℝ)⁻¹ :=
  (a.reduction hp hu hw).compare (ratio_pos i).le
    (ih _ (C.mono a.down (child_ge hu)) a.center.smaller)
    (fun j => ih _ (C.mono (a.child j) (child_ge hu)) (a.smaller j))

end SarnakK.PrimeTransfer.MarkWave.LiftProblem.KernelClass
