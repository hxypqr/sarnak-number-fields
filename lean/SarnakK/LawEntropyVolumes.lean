module

public import SarnakK.LawEntropySpan

/-!
# Uniform bounds on the site counts and the public modulus

The bounds are independent of the selected cells. They follow solely
from the gaps between the dyadic ranges.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw.EntropyGrid.Chain
open NumberField Hecke Seed CellLaw EntropyScale
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K} {C L : ℕ}
    {P : Source A} {G : Mesh K C L} {u : ℝ} (B : Chain P G u)
local notation "dK" => Module.finrank ℚ K

theorem lo_zero : B.lo 0 = 1 := by simp [lo,scale_zero]

theorem hi_zero : B.hi 0 = 1 := by simp [hi]

theorem hi_one (j : ℕ) : 1 ≤ B.hi j := by
  unfold hi
  split
  · exact le_rfl
  · exact scale_one K _

theorem hi_bound (j : ℕ) : B.hi j ≤ scale K (B.start (j*width u) / 8) := by
  unfold hi
  split
  · exact scale_one K _
  · exact le_rfl

theorem range_hi (j : ℕ) (b : (B.layer j).Tuple) :
    B.hi j * (B.layer j).spanSize b ≤ B.hi (j+1) := by
  refine (mul_le_mul_of_nonneg_right (B.hi_bound j) ((B.layer j).spanSize_pos b).le).trans ?_
  rw [hi,ite_eq_right (Nat.succ_ne_zero j),Nat.succ_mul]
  exact B.area (j*width u) (width u) b

theorem bill_x (j : ℕ) (s : (B.layer j).S) (t : (B.layer j).J s) :
    B.bill j ≤ (B.layer j).x s t := by
  have hh := B.five.trans (B.base_le (j*width u))
  refine ((scale_strict K).monotone ?_).trans (((B.level j s).x_bounds t).1)
  change B.start (j*width u) / 2 ≤ B.start (j*width u+s.val)-1
  have h := B.strict.monotone (Nat.le_add_right (j*width u) s.val)
  omega

theorem period (j : ℕ) (b : (B.layer j).Tuple) : B.bill j ≤ (B.layer j).spanSize b := by
  let i : Fin (width u) := ⟨0,B.width_pos⟩
  exact (B.bill_x j i (b i)).trans ((B.layer j).slot_le_span b
    (fun s => (scale_one K _).trans (B.bill_x j s (b s))) i)

theorem lower_growth (j : ℕ) : B.first * 2^j ≤ B.start (j * width u) := by
  have h (i : ℕ) : B.first * 2^i ≤ B.start i := by
    induction i with
    | zero => rw [pow_zero,mul_one,start]
    | succ i ih =>
      rw [pow_succ,← mul_assoc]
      have hg := B.growth i
      omega
  exact (h j).trans (B.strict.monotone (Nat.le_mul_of_pos_right _ B.width_pos))

theorem range_lo (j : ℕ) (b : (B.layer j).Tuple) :
    B.lo (j+1) ≤ B.lo j * (B.layer j).spanSize b := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (B.period j b) (scale_pos _ _).le)
  rw [lo,lo,bill,← scale_add]
  refine (scale_strict K).monotone ?_
  have h : B.first/2 * 2^j ≤ B.start (j*width u)/2 := by
    rw [Nat.le_div_iff_mul_le (by decide),Nat.mul_right_comm]
    exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self B.first 2)).trans (B.lower_growth j)
  have hp : 0 < (2:ℕ)^j := by positivity
  rw [show (2:ℕ)^(j+1) - 1 = 2^j-1+2^j by rw [pow_succ];omega,Nat.mul_add]
  exact Nat.add_le_add_left h _

theorem charge (hc : 1 + residueFactor K ≤ scale K B.first)
    (j : ℕ) (b : (B.layer j).Tuple) :
    B.bill j + residueFactor K * (B.layer j).spanSize b ≤ B.bill (j+1) := by
  have hx : (B.layer j).spanSize b ≤ B.hi (j+1) :=
    (le_mul_of_one_le_left ((B.layer j).spanSize_pos b).le (B.hi_one j)).trans (B.range_hi j b)
  calc
    _ ≤ (1 + residueFactor K) * (B.layer j).spanSize b := by
      rw [add_mul,one_mul]
      exact add_le_add (B.period j b) le_rfl
    _ ≤ scale K B.first * scale K (B.start ((j+1)*width u)/8) :=
      mul_le_mul hc (hx.trans (B.hi_bound _)) ((B.layer j).spanSize_pos b).le (scale_pos _ _).le
    _ ≤ _ := by
      rw [← scale_add,bill]
      apply (scale_strict K).monotone
      have hg := B.growth 0
      change 16 * B.first ≤ B.start 1 at hg
      have hs := B.strict.monotone (show 1 ≤ (j+1)*width u by
        exact Nat.mul_pos (Nat.succ_pos j) B.width_pos)
      omega

theorem separate {c L₀ : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L₀)
    (hb : c * (2 * L₀+1)^dK ≤ scale K (B.first/2))
    (j : ℕ) (s : (B.layer j).S) (t : (B.layer j).J s) :
    c * (B.hi j * (2 * L₀+1)^dK) < (B.layer j).x s t := by
  have h := B.five.trans (B.base_le (j*width u))
  rw [mul_left_comm]
  refine lt_of_le_of_lt (mul_le_mul (B.hi_bound j) hb (by positivity) (scale_pos K _).le) ?_
  rw [← scale_add]
  refine lt_of_lt_of_le ((scale_strict K) ?_) ((B.level j s).x_bounds t).1
  change _ < B.start (j*width u+s.val) - 1
  have hl := B.base_le (j*width u)
  have hs := B.strict.monotone (Nat.le_add_right (j*width u) s.val)
  omega

end SarnakK.OrdinaryLaw.EntropyGrid.Chain
