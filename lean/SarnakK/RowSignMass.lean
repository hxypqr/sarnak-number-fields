module

public import SarnakK.RowSignDichotomy
public import SarnakK.RowSignTravel

/-!
# Counting lifted vertices and edges relative to the unscreened volume
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

open Overlap
open ColourMatrix (column applyReal IntegralOver)
variable {I P S : Finset (𝓞 K)} {G : Arcs I P} {t D U : ℝ}
    {e : Coordinates K} {d r n : ℕ}

variable {A : Stage e r} {W : EdgeBook e r I P}
    {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}
    {T E : ℝ} {k : ℕ}


variable {C α M Y s x : ℝ}

theorem volume_quotient (hy : 0 < Y) (ha : 0 < α) (hc : 0 < C)
    (ht : 0 < t) (hx : 0 ≤ x) (hD : 128*C/α ≤ D)
    {p : ℕ} (hp : 1 ≤ t*D^p) (hv : 1 ≤ 8*C/(α*Y)/t*x) :
    16*Y ≤ D^(1+2*p)*(t*x) := by
  have hb : α*Y*t ≤ 8*C*x := by
    rw [div_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul] at hv
    exact hv
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  calc
    _ ≤ 16*Y*(t*D^p) := le_mul_of_one_le_right (by positivity) hp
    _ ≤ 128*C/α*(D^p*x) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ ha]
      linarith only [mul_le_mul_of_nonneg_right hb (pow_nonneg hd.le p)]
    _ ≤ D*(D^p*x) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ ≤ D*(D^p*x)*(t*D^p) := le_mul_of_one_le_right (by positivity) hp
    _ = _ := by rw [pow_add,pow_one,mul_comm 2 p,pow_mul]; ring

theorem volume_floor (hD : 1 ≤ D) (hY : 0 ≤ Y) {p l j : ℕ} (hj : p+l ≤ j)
    (hv : 16*Y ≤ D^l*(t*x)) :
    16*D^p*(⌊Y/D^j⌋₊:ℝ) ≤ t*x := by
  have hd := zero_lt_one.trans_le hD
  apply le_of_mul_le_mul_left _ (pow_pos hd l)
  refine le_trans ?_ hv
  rw [show D^l * (16*D^p*(⌊Y/D^j⌋₊:ℝ)) = 16*(D^(p+l)*(⌊Y/D^j⌋₊:ℝ)) by rw [pow_add]; ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD hj) (by positivity)).trans
    (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity)))

theorem volume_result (hy : 0 < Y) (ht : 0 < t) (ht' : t ≤ 2) (hx : 0 ≤ x)
    (hD : 1 ≤ D) {N f : ℝ} {l : ℕ} (hv : 16*Y ≤ D^l*(t*x))
    (he : x*(t*N^2/2) ≤ f) (m : ℕ) (hm : l ≤ m) :
    Y ≤ D^m*x ∧ Y*N^2 ≤ D^m*f := by
  have hd := pow_pos (zero_lt_one.trans_le hD) l
  have hl := pow_le_pow_right₀ hD hm
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hl hx)
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht' hx) hd.le
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl
    ((by positivity : 0 ≤ x*(t*N^2/2)).trans he))
  have h := mul_le_mul_of_nonneg_right hv (sq_nonneg N)
  have h' := mul_le_mul_of_nonneg_left he hd.le
  linarith only [h,h',show 0 ≤ Y*N^2 by positivity]

theorem Prices.mono {L : Ladder A.law.scale T k} {M' : ℝ}
    (h : Prices A C L M) (hm : M ≤ M') : Prices A C L M' :=
  ⟨h.start.trans hm,h.final.trans hm,h.marks.trans hm,h.shifts.trans hm,h.classes.trans hm,
    h.close.trans hm,h.frame.trans hm,h.form.trans hm,h.test.trans hm,h.width.trans hm⟩

end SarnakK.SimLift
