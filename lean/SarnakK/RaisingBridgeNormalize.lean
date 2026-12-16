module

public import SarnakK.RaisingBridgeHorizontalForm
public import SarnakK.RaisingBridgeFreeze

/-!
# Normalizing a horizontal relation with a signed integer divisor

The degree does not increase under normalization. Clearing the
new denominator multiplies the old denominator by the absolute value
of one integer coefficient and changes at most the sign of the
integer polynomial.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Horizontal
open MvPolynomial
open scoped Classical

theorem Relation.normalize {ι : Type} {f : (ι → ℝ) → ℝ} {W : Set (ι → ℝ)}
    {s d : ℕ} {B : ℝ} (h : Relation s f W d B) {z : ℤ} (hz : z ≠ 0) :
    Relation s (fun x => (z:ℝ)⁻¹ * f x) W (d*z.natAbs) B := by
  obtain ⟨P,hP,h⟩ := h
  have hz' : (z:ℝ) ≠ 0 := by exact_mod_cast hz
  have hab : (z.natAbs:ℝ) = |(z:ℝ)| := by simp
  rcases lt_or_gt_of_ne hz with hn|hp
  · refine ⟨-P,by simpa using hP,?_⟩
    intro x hx
    dsimp only
    rw [map_neg,Nat.cast_mul,hab,abs_of_neg (by exact_mod_cast hn : (z:ℝ) < 0)]
    have he : (d:ℝ)* -(z:ℝ) * ((z:ℝ)⁻¹ * f x) = -((d:ℝ)*f x) := by
      field_simp
    rw [he,neg_sub_neg,abs_sub_comm]
    exact h x hx
  refine ⟨P,hP,?_⟩
  intro x hx
  dsimp only
  rw [Nat.cast_mul,hab,abs_of_pos (by exact_mod_cast hp : 0 < (z:ℝ)),
    mul_assoc (d:ℝ),mul_inv_cancel_left₀ hz']
  exact h x hx

end SarnakK.Horizontal

namespace SarnakK.PrimeTransfer.HorizontalForm
open NumberField Malcev PowerPath Horizontal MvPolynomial OrdinaryLaw
open scoped Classical

variable {p : Presentation} {M : Realization p} {s D E : ℕ}
    (w : HorizontalForm M s D)

def normalized (j : Fin p.dim) (hj : w.coefficient j ≠ 0) (h : NilSize M s D)
    (hlip : ∀ t : ℝ, |t| ≤ 1 → p.L * ‖M.law.coord (line M j t)‖ ≤ E * |t|) :
    NormalLine M s E where
  χ x := (w.coefficient j:ℝ)⁻¹ * w.value x
  add x y := by rw [w.value_add,mul_add]
  form := C (w.coefficient j:ℝ)⁻¹ * w.realPoly
  degree := (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact w.degree_real)
  character x := by rw [map_mul,eval_C]; rfl
  u := line M j
  flow := line_add j h.exactAction
  right t := by
    have h' : (w.coefficient j:ℝ) ≠ 0 := by exact_mod_cast hj
    rw [w.value_line h,mul_comm t,inv_mul_cancel_left₀ h']
  integral n := by rw [line_int _ h.exactAction]; exact M.axis _ _
  poly i := unitPoly (linePoly (p := p) j i)
  power i := (unitPoly_degree _).trans ((line_degree j h.exactAction i).trans (h.weight i))
  path t i := by rw [line_coord,unitPoly_eval]
  lip := hlip

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

theorem normalized_window (j : Fin p.dim) (hj : w.coefficient j ≠ 0) (h : NilSize M s D)
    (hlip : ∀ t : ℝ, |t| ≤ 1 → p.L * ‖M.law.coord (line M j t)‖ ≤ E * |t|)
    {z : 𝓞 K} {R : ℝ}
    {g : Fin p.dim → MvPolynomial (Fin dK) ℝ} (hg : ∀ i, (g i).totalDegree ≤ s)
    {d : ℕ} (hd : 0 < d) (hd' : d*(w.coefficient j).natAbs ≤ E)
    (hrel : Horizontal.Relation s (fun x => w.value (M.law.coord.symm (coords g x)))
      (Metric.closedBall (rawTime e z) R) d E) :
    HorizontalWindow (w.normalized j hj h hlip) e z R (fun n => coords g (rawTime e n)) :=
  (w.normalized j hj h hlip).window hg
    (Nat.mul_pos hd (Int.natAbs_pos.mpr hj)) hd' (hrel.normalize hj)

end SarnakK.PrimeTransfer.HorizontalForm
