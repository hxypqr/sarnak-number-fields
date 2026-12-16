module

public import SarnakK.LawEntropyFits

/-!
# The nominal volume in a consecutive block of slots

A single exponential scale bounds every possible product, including
the empty product. The last nominal factor dominates the entire block
preceding it. This supplies the distinguished index in the atom bound.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw.EntropyGrid
open NumberField Hecke Seed CellLaw EntropyScale
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K} {C L : ℕ}
    {P : Source A} {G : Mesh K C L} {u : ℝ}

theorem scale_zero (K : Type) [Field K] [NumberField K] : scale K 0 = 1 := by
  simp [scale]

theorem scale_strict (K : Type) [Field K] [NumberField K] : StrictMono (scale K) :=
  fun _ _ h => Nat.cast_lt.mpr (Nat.pow_lt_pow_right (base_gt K) h)

theorem scale_one (K : Type) [Field K] [NumberField K] (i : ℕ) : 1 ≤ scale K i :=
  (scale_zero K).symm.le.trans ((scale_strict K).monotone (Nat.zero_le _))

theorem scale_add (K : Type) [Field K] [NumberField K] (a b : ℕ) :
    scale K (a+b) = scale K a * scale K b := by rw [scale,pow_add,Nat.cast_mul]; rfl

theorem Range.x_bounds (Y : Range P G) (j : Y.Cell) :
    scale K (Y.start - 1) ≤ Y.x j ∧ Y.x j ≤ scale K Y.stop := by
  refine ⟨?_,(Nat.cast_le.mpr (band_upper A (Y.member j (Y.least j).choose))).trans
    ((scale_strict K).monotone (show j.1.val + 1 ≤ Y.stop from Y.upper j))⟩
  have h : 2 ≤ scale K 1 := by
    rw [scale,pow_one]
    exact_mod_cast (show 2 ≤ base K from base_gt K)
  have hd := Y.five
  calc
    _ ≤ 3/4 * (scale K (Y.start-1) * scale K 1) := by
      nlinarith [scale_pos K (Y.start-1)]
    _ = 3/4 * scale K Y.start := by rw [← scale_add,Nat.sub_add_cancel (by omega)]
    _ ≤ 3/4 * scale K j.1 := mul_le_mul_of_nonneg_left
      ((scale_strict K).monotone (Y.lower j)) (by norm_num)
    _ ≤ _ := (Y.limits j (Y.least j).choose).1

namespace Chain

variable (B : Chain P G u)

abbrev block (a l : ℕ) := slots (fun i : Fin l => B.slot (a+i))

include B in
theorem width_pos : 0 < width u := by
  have h : 1 ≤ (width u : ℝ) := (by linarith [B.log] : 1 ≤ 5 * Real.log u).trans (Nat.le_ceil _)
  exact_mod_cast h

theorem block_step (a l : ℕ) (b : (B.block a (l+1)).Tuple) :
    (B.block a (l+1)).spanSize b =
      (B.block a l).spanSize (fun i : Fin l => b i.castSucc) *
        (B.slot (a+l)).x (b (Fin.last l)) := by
  exact Fin.prod_univ_castSucc (fun i : Fin (l+1) => (B.slot (a+i)).x (b i))

theorem area (a l : ℕ) (b : (B.block a l).Tuple) :
    scale K (B.start a / 8) * (B.block a l).spanSize b ≤ scale K (B.start (a+l) / 8) := by
  induction l with
  | zero =>
    have h : (B.block a 0).spanSize b = 1 :=
      Finset.prod_eq_one fun i _ => Fin.elim0 i
    rw [h,mul_one,Nat.add_zero]
  | succ l ih =>
    rw [B.block_step,← mul_assoc]
    refine (mul_le_mul (ih (fun i : Fin l => b i.castSucc))
      ((B.slot (a+l)).x_bounds _).2 ((B.slot (a+l)).x_pos _).le (scale_pos _ _).le).trans ?_
    rw [← scale_add,Nat.add_succ,B.start_next]
    refine (scale_strict K).monotone ?_
    have h : B.start (a+l) ≤ (B.slot (a+l)).stop :=
      Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < 2) _)
    omega

theorem block_upper (a l : ℕ) (b : (B.block a l).Tuple) :
    (B.block a l).spanSize b ≤ scale K (B.start (a+l) / 8) :=
  (le_mul_of_one_le_left ((B.block a l).spanSize_pos b).le (scale_one K _)).trans (B.area a l b)

theorem block_lower (a l : ℕ) (b : (B.block a l).Tuple) (i : Fin l) :
    scale K (B.start a-1) ≤ (B.block a l).x i (b i) :=
  ((scale_strict K).monotone (Nat.sub_le_sub_right (B.strict.monotone (Nat.le_add_right a i)) _)).trans
    ((B.slot (a+i)).x_bounds _).1

theorem dominant (a l : ℕ) (b : (B.block a (l+1)).Tuple) :
    (B.block a (l+1)).spanSize b ≤ ((B.block a (l+1)).x (Fin.last l) (b (Fin.last l)))^2 := by
  rw [B.block_step,sq]
  refine mul_le_mul_of_nonneg_right
    ((B.block_upper _ _ _).trans (((scale_strict K).monotone ?_).trans
      ((B.slot (a+l)).x_bounds _).1)) ((B.slot (a+l)).x_pos _).le
  change B.start (a+l) / 8 ≤ B.start (a+l) - 1
  have := B.start_pos (a+l)
  omega

theorem block_dominant (a l : ℕ) (hl : 0 < l) :
    ∃ s : (B.block a l).S, ∀ b : (B.block a l).Tuple,
      (B.block a l).spanSize b ≤ ((B.block a l).x s (b s))^2 := by
  cases l with
  | zero => exact False.elim (by omega)
  | succ l => exact ⟨Fin.last l,B.dominant a l⟩

end Chain
end SarnakK.OrdinaryLaw.EntropyGrid
