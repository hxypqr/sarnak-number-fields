module

public import SarnakK.RowSignBand
public import SarnakK.RowSignLadder
public import SarnakK.RowSignChoice

/-!
# A single width budget for all comparison, marking and CRT operations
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

def Stage.Fits (A : Stage e r) (Q C T : ℝ) (k : ℕ) : Prop :=
  1 ≤ Q ∧ 1 ≤ T ∧ (C*Q)^4 *
    gridWidth A.d (2*A.price (transitPrice A.law.scale T k) (k+k+(k+k))) ≤ A.h

def Stage.Eligible (A : Stage e r) (x : 𝓞 K) (T : ℝ) (k : ℕ) : Prop :=
  A.Free x (transitPrice A.law.scale T k) (k+k+(k+k))

def markCount (r : ℕ) (B T : ℝ) (k : ℕ) : ℕ :=
  2 * shiftCost r (transitPrice B T k) (k+k+(k+k))

theorem product_norm (e : Coordinates K) (a b : 𝓞 K) :
    ‖timeMul e (a*b)‖ ≤ ‖timeMul e a‖ * ‖timeMul e b‖ := by
  have he : timeMul e (a*b) = (timeMul e a).comp (timeMul e b) := by
    ext x i
    rw [timeMul_mul]
    rfl
  rw [he]
  exact ContinuousLinearMap.opNorm_comp_le _ _

theorem Band.two (b : Band e P Q C) {x y : 𝓞 K} (hx : x ∈ P) (hy : y ∈ P) :
    ‖timeMul e (x*y)‖ ≤ (C*Q)^2 := by
  rw [sq]
  exact (product_norm e x y).trans (mul_le_mul (b.expand _ hx) (b.expand _ hy)
    (norm_nonneg _) ((norm_nonneg _).trans (b.expand _ hx)))

theorem Band.four (b : Band e P Q C) {p q a c : 𝓞 K}
    (hp : p ∈ P) (hq : q ∈ P) (ha : a ∈ P) (hc : c ∈ P) :
    ‖timeMul e (p*q*(a*c))‖ ≤ (C*Q)^4 := by
  rw [show 4 = 2+2 from rfl,pow_add]
  exact (product_norm _ _ _).trans
    (mul_le_mul (b.two hp hq) (b.two ha hc) (norm_nonneg _) (sq_nonneg _))

theorem Stage.Fits.room (h : A.Fits Q C T k) (hc : 1 ≤ C) {a : 𝓞 K}
    (hsmall : ‖timeMul e a‖ ≤ (C*Q)^4) :
    A.Room a (transitPrice A.law.scale T k) (k+k+(k+k)) := by
  have hh := A.law.pos
  have hq := h.1
  have ht := h.2.1
  have h₁ : 1 ≤ transitPrice A.law.scale T k :=
    (ht.trans (mergePrice_ge hh ht _)).trans (transitPrice_ge hh ht _)
  have hp : 0 ≤ A.price (transitPrice A.law.scale T k) (k+k+(k+k)) := by
    unfold price; positivity
  have hw : gridWidth A.d (A.price (transitPrice A.law.scale T k) (k+k+(k+k))) ≤
      gridWidth A.d (2*A.price (transitPrice A.law.scale T k) (k+k+(k+k))) := by
    unfold gridWidth
    gcongr
    linarith
  exact (mul_le_mul hsmall hw (gridWidth_pos _ _).le (by positivity)).trans h.2.2

theorem Stage.Fits.triples (h : A.Fits Q C T k) (b : Band e P Q C) {p q a : 𝓞 K}
    (hp : p ∈ P) (hq : q ∈ P) (ha : a ∈ P) : A.Room (p*q*a) T k := by
  have hc := b.one
  have hq' := h.1
  have ht := h.2.1
  have hl : T ≤ transitPrice A.law.scale T k :=
    (mergePrice_ge A.law.pos ht _).trans (transitPrice_ge A.law.pos ht _)
  refine Stage.Room.mono (h.room hc ?_) ht hl (by omega)
  have hs := (product_norm e (p*q) a).trans
    (mul_le_mul (b.two hp hq) (b.expand _ ha) (norm_nonneg _) (sq_nonneg _))
  rw [← pow_succ] at hs
  exact hs.trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hc hq') (by decide))

set_option maxHeartbeats 900000 in
theorem Stage.Fits.safe (h : A.Fits Q C T k) (b : Band e P Q C)
    (hf : ∀ x ∈ I, A.Eligible x T k) :
    ∃ marks : 𝓞 K → Finset ℕ, (∀ x ∈ I, (marks x).card ≤ markCount r A.law.scale T k) ∧
      Safe A P marks T k := by
  have hw : 1 ≤ C*Q := one_le_mul_of_one_le_of_one_le b.one h.1
  have hfit (p : 𝓞 K) (hp : p ∈ P) (q : 𝓞 K) (hq : q ∈ P)
      (a : 𝓞 K) (ha : a ∈ P) (c : 𝓞 K) (hc : c ∈ P) :=
    (mul_le_mul_of_nonneg_right (b.four hp hq ha hc)
      (gridWidth_pos A.d (2*A.price (transitPrice A.law.scale T k) (k+k+(k+k)))).le).trans h.2.2
  choose m hm hclear using fun x : ↥I => Stage.Free.mark (hf _ x.property) P b.prime hfit
  let marks (x : 𝓞 K) := if hx : x ∈ I then m ⟨x,hx⟩ else P.image rationalBelow
  refine ⟨marks,?_,b.prime,fun p hp q hq => h.room b.one ((b.two hp hq).trans
    (pow_le_pow_right₀ hw (by decide))),?_⟩
  · intro x hx
    simpa only [marks,dite_eq_left hx,markCount] using hm ⟨x,hx⟩
  intro x p hp q hq h₁ h₂
  by_cases hx : x ∈ I
  · simp only [marks,dite_eq_left hx] at h₁ h₂
    exact hclear ⟨x,hx⟩ p hp q hq h₁ h₂
  simp only [marks,dite_eq_right hx] at h₁
  exact (h₁ (Finset.mem_image_of_mem _ hp)).elim

end SarnakK.SimLift
