module

public import SarnakK.RowSignPacking

/-!
# Three-step and rectangular proximity with a common occupancy bound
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

variable {e : Coordinates K} {I P : Finset (𝓞 K)} {Q C T : ℝ} {k r : ℕ} {A : Stage e r}
local notation "dK" => Module.finrank ℚ K

def site (e : Coordinates K) (x : ↥I × ↥P) : V :=
  timeMul e x.2.val (rawTime e x.1.val)

def Close (e : Coordinates K) (C Q h T : ℝ) (a b : ↥I × ↥P) : Prop :=
  ‖site e a - site e b‖ ≤ 3*C^2*(C*T*Q*h)

def occupancy (d : ℕ) (C T : ℝ) : ℕ := (2*⌈3*C^5*T⌉₊+1)^d

theorem Band.occupancy (b : Band e P Q C) {h : ℕ} (hh : 0 < h) (hs : SeparatedCentres I h)
    (a : ↥I × ↥P) (p : ↥P) (T : ℝ) :
    (Finset.univ.filter fun x : ↥I => Close e C Q h T a (x,p)).card ≤
      SimLift.occupancy dK C T := by
  obtain ⟨z,hz⟩ := (timeMulEquiv e (b.ne p.property)).surjective (site e a)
  rw [timeMulEquiv_apply] at hz
  let S := Finset.univ.filter fun x : ↥I => Close e C Q h T a (x,p)
  have hw (x : ↥I) (hx : x ∈ S) : ‖rawTime e x.val - z‖ ≤ (3*C^4*T)*h := by
    have hx' := (Finset.mem_filter.mp hx).2
    change ‖site e a - timeMul e p.val (rawTime e x.val)‖ ≤ _ at hx'
    rw [← hz,norm_sub_rev,← map_sub] at hx'
    apply le_of_mul_le_mul_left _ b.positive
    exact ((b.lower _ p.property _).trans
      (mul_le_mul_of_nonneg_left hx' (zero_le_one.trans b.one))).trans_eq (by ring)
  have hc := b.packing hh hs S z hw
  rw [show C * (3*C^4*T) = 3*C^5*T by ring] at hc
  exact hc

theorem Band.triple (b : Band e P Q C) {x y z w : ↥I × ↥P}
    (h : Related A x.1.val x.2.val y.1.val y.2.val T k)
    (h' : Related A y.1.val y.2.val z.1.val z.2.val T k)
    (h'' : Related A z.1.val z.2.val w.1.val w.2.val T k) :
    Close e C Q A.h T x w := by
  let R := C*T*Q*A.h
  have h₁ : ‖site e x - site e y‖ ≤ R := h.location (b.ne y.2.property) (b.expand _ y.2.property)
  have h₂ : ‖site e y - site e z‖ ≤ R := h'.location (b.ne z.2.property) (b.expand _ z.2.property)
  have h₃ : ‖site e z - site e w‖ ≤ R := h''.location (b.ne w.2.property) (b.expand _ w.2.property)
  have hr := (norm_nonneg _).trans h₁
  refine (norm_sub_le_norm_sub_add_norm_sub _ (site e y) _).trans ?_
  refine (add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ (site e z) _).trans
    (add_le_add h₂ h₃))).trans ?_
  rw [show R + (R+R) = 3*R by ring]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ b.one)) hr

set_option maxHeartbeats 1300000 in
theorem Band.square (b : Band e P Q C) {x x' y y' : ↥I} {p q c s : ↥P}
    (h : Related A x.val p.val y.val q.val T k)
    (h' : Related A x'.val p.val y'.val q.val T k)
    (h'' : Related A x.val c.val x'.val s.val T k) :
    Close e C Q A.h T (y,c) (y',s) := by
  let R := C*T*Q*A.h
  have h₁ : ‖site e (x,p) - site e (y,q)‖ ≤ R :=
    h.location (b.ne q.property) (b.expand _ q.property)
  have h₂ : ‖site e (x',p) - site e (y',q)‖ ≤ R :=
    h'.location (b.ne q.property) (b.expand _ q.property)
  have h₃ : ‖site e (x,c) - site e (x',s)‖ ≤ R :=
    h''.location (b.ne s.property) (b.expand _ s.property)
  have hh (a : ↥P) (t : V) (ht : ‖t‖ ≤ R) : ‖timeMul e a.val t‖ ≤ C*Q*R :=
    ((timeMul e a.val).le_opNorm _).trans (mul_le_mul (b.expand _ a.property) ht
      (norm_nonneg _) ((norm_nonneg _).trans (b.expand _ a.property)))
  have he : timeMul e q.val (site e (y,c) - site e (y',s)) =
      timeMul e p.val (site e (x,c) - site e (x',s)) +
      timeMul e s.val (site e (x',p) - site e (y',q)) -
      timeMul e c.val (site e (x,p) - site e (y,q)) := by
    simp only [map_sub,site,← timeMul_mul]
    rw [mul_comm p.val c.val,mul_comm p.val s.val,mul_comm q.val c.val,mul_comm q.val s.val]
    abel
  apply le_of_mul_le_mul_left _ b.positive
  refine (b.lower _ q.property _).trans ?_
  rw [he]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (hh p _ h₃) (hh s _ h₂))) (hh c _ h₁)))
    (zero_le_one.trans b.one)).trans_eq ?_
  unfold R
  ring

end SarnakK.SimLift
