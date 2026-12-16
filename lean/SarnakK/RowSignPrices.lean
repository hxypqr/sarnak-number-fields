module

public import SarnakK.RowSignPowerCost
public import SarnakK.RowSignHorizontal

/-!
# Common price for the horizontal branch, CRT marking and combinatorial frame
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {r k d : ℕ} {B T : ℝ}
local notation "dK" => Module.finrank ℚ K

def Ladder.guard (L : Ladder B T k) := transitPrice B (L.cost 51) (L.deg 51)
def Ladder.degree (L : Ladder B T k) := L.deg 51 + L.deg 51 + (L.deg 51 + L.deg 51)

structure Prices (A : Stage e r) (C : ℝ) {T : ℝ} (L : Ladder A.law.scale T k)
    (M : ℝ) : Prop where
  start : T ≤ M
  final : L.cost 51 ≤ M
  marks : (markCount r A.law.scale (L.cost 51) (L.deg 51):ℝ) ≤ M
  shifts : (shiftCost r L.guard L.degree:ℝ) ≤ M
  classes : (shiftCost r (L.cost 0) (L.deg 0):ℝ) ≤ M
  close : (occupancy dK C (L.cost 51):ℝ) ≤ M
  frame : (frameCount dK r L C:ℝ) ≤ M
  form : 2*A.law.scale*⌈2*(L.guard*2^L.degree)⌉₊ ≤ M
  test : A.price L.guard L.degree ≤ M
  width : C^4*gridWidth A.d (2*A.price L.guard L.degree) ≤ M

theorem Prices.fits {A : Stage e r} {C M Q T : ℝ} {L : Ladder A.law.scale T k}
    (h : Prices A C L M) (ht : 1 ≤ T) (hq : 1 ≤ Q) (hm : M ≤ Q) (hh : Q^20 ≤ A.h) :
    A.Fits Q C (L.cost 51) (L.deg 51) := by
  refine ⟨hq,ht.trans (L.floor A.law.pos ht _),?_⟩
  rw [mul_pow,mul_right_comm]
  apply (mul_le_mul_of_nonneg_right (h.width.trans hm) (pow_nonneg (zero_le_one.trans hq) 4)).trans
  rw [← pow_succ']
  exact (pow_le_pow_right₀ hq (by decide)).trans hh

theorem Prices.horizontal {A : Stage e r} {C M T : ℝ} {L : Ladder A.law.scale T k}
    (h : Prices A C L M) (I : Finset (𝓞 K)) (m : ℕ) :
    HorizontalCase A I m M M ∨ ∃ S ⊆ I, ((I \ S).card:ℝ) ≤ M * m ∧
      ∀ x ∈ S, A.Eligible x (L.cost 51) (L.deg 51) := by
  rcases A.horizontal I m L.guard L.degree with ⟨w,hw,hb,S,hS,hs,hx⟩ | ⟨S,hS,hc,hf⟩
  · refine Or.inl ⟨w,hw,fun i => (hb i).trans h.form,S,hS,hs,?_⟩
    intro x hx'
    obtain ⟨p,hp,hr⟩ := hx _ hx'
    exact ⟨p,hp,fun t ht => (hr t ht).trans h.test⟩
  refine Or.inr ⟨S,hS,?_,hf⟩
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_mul] at hc'
  exact hc'.trans (mul_le_mul_of_nonneg_right h.shifts (by positivity))

end SarnakK.SimLift
