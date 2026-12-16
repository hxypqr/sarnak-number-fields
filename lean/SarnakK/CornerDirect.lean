module

public import SarnakK.CornerComparison

/-!
# A direct uniformity estimate using the first two singleton vertices
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.DifferenceLaw
open Finset Filter
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] {n : ℕ}

variable [Fintype G] {α : Type} [Fintype α]

/-- The first opposite face knows the second step. Thus the mask can
read x + h₁ - h₂ while the two singleton vertices are both confined
to the same small box. -/
def readCut (u : G → ℂ) (t : List G) (x : G) :=
  u (x+t.headD 0-t.tail.headD 0)

omit [Fintype G] in
theorem dual_readCut {u : G → ℂ} (hu : UnitTest u) (n : ℕ) :
    Dual (n+1) (readCut u) :=
  Dual.first n (B := fun t x => u (x-t.headD 0)) (fun _ _ => hu _)

set_option maxHeartbeats 1100000 in
theorem corner_direct (C : Finset G) (f w r₀ : G → ℂ) (r : G → ℝ)
    (π : G → α) (v : (BitFace (n+1) → α) → ℂ) (hv : UnitTest v)
    (hu : UnitTest r₀)
    (h : ∀ x t, t.length = n+1 → (∀ u ∈ t, x+u ∈ C) →
      |(f x * w x).re - (f x * (readCut r₀ t x * v (faceColours π (n+1) t x))).re| ≤ r x)
    {a : ℝ} (ha : 0 ≤ a)
    (hbig : (Fintype.card G : ℝ) * ((Fintype.card (BitFace (n+1) → α) : ℝ) * a) <
      gateMass C ^ (n+1) * (|(∑ x, f x*w x).re| - ∑ x, r x)) :
    a^(2^(n+1) : ℕ) ≤ gowersPower n f := by
  by_contra! hf
  have hb := against_table f π v hv
    ((dual_singletonMask C (n+1)).product (dual_readCut hu n)) ha hf.le
  have he := completion_error C (n+1) f w r
    (fun t x => readCut r₀ t x * v (faceColours π (n+1) t x)) h
  simp only [mul_assoc] at hb
  have hle := he.trans hb
  simp only [uniform_avg,Fintype.expect_eq_sum_div_card,abs_div,Nat.abs_cast,
    ← sub_div,← mul_div_assoc] at hle
  rw [Complex.re_sum,mul_comm (Fintype.card G : ℝ)] at hbig
  exact hbig.not_ge ((div_le_iff₀ (by positivity : 0 < (Fintype.card G : ℝ))).mp hle)

end SarnakK.DifferenceLaw
