module

public import SarnakK.RealizeKPairLog
public import SarnakK.RowSignCompare

/-!
# A two-step quotient in logarithmic coordinates

The alternating form is the cross term in the multiplication law
itself. The central row can absorb both the denominator of the bracket
and the factor of two in the Baker–Campbell–Hausdorff formula.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev SimLift
open scoped Classical BigOperators

variable {p : Presentation} {M : Realization p} {s D r B : ℕ} {h : NilSize M s D}

structure SkewQuotient (h : NilSize M s D) (r B : ℕ) where
  law : SkewLaw r
  nonzero : law.B ≠ 0
  scale : law.scale ≤ B
  horizontal : Fin r → Fin p.dim → ℤ
  central : Fin p.dim → ℤ
  hbound : ∀ i j, (horizontal i j).natAbs ≤ B
  cbound : ∀ j, (central j).natAbs ≤ B
  π : M.G → (Fin r → ℝ) × ℝ
  first : ∀ x i, (π x).1 i = ∑ j, (horizontal i j:ℝ) * logarithm h x j
  second : ∀ x, (π x).2 = ∑ j, (central j:ℝ) * logarithm h x j
  map_mul : ∀ x y, π (x*y) = TwoStep.mul law.B (π x) (π y)
  onto : Function.Surjective (fun x => (π x).1)

namespace SkewQuotient

theorem map_one (Q : SkewQuotient h r B) : Q.π 1 = 0 := by
  apply Prod.ext
  · funext i
    simp [Q.first,log_one]
  simp [Q.second,log_one]

theorem map_inv (Q : SkewQuotient h r B) (x : M.G) : Q.π (x⁻¹) = TwoStep.inverse (Q.π x) := by
  have he := TwoStep.cancel_left Q.law.B Q.law.alt (Q.π x) (Q.π (x⁻¹))
  rw [← Q.map_mul,mul_inv_cancel,Q.map_one] at he
  simpa [TwoStep.mul] using he.symm

end SkewQuotient
end SarnakK.PrimeTransfer.MarkWave.NilPair
