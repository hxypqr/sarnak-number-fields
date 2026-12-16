module

public import SarnakK.DetectKWall

/-!
# Lifting rounded increments through a nonzero integral frequency
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic
open MeasureTheory AddCircle Vertical
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {M L B r : ℕ} (A : X.CentralData 1 M)


local notation "J" => Fin (Module.finrank ℚ K)

def integralSlope (e : Coordinates K) (n : J → ℤ) (t : 𝓞 K) :=
  ∑ i, e t i * n i

theorem integralSlope_add (n : J → ℤ) (x y : 𝓞 K) :
    integralSlope e n (x+y) = integralSlope e n x + integralSlope e n y := by
  simp only [integralSlope,map_add,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem integralSlope_basis (n : J → ℤ) (i : J) :
    integralSlope e n (timeBasis e i) = n i := by
  simp [integralSlope,timeBasis,Pi.single_apply]

theorem signed_denom {m : ℤ} (hm : m ≠ 0) (z : ℤ) :
    Denom m.natAbs ((z:ℝ)/m) := by
  have hm' : (m:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  rcases le_total 0 m with hp|hp
  · refine ⟨z,?_⟩
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg hp,mul_div_cancel₀ _ hm']
  refine ⟨-z,?_⟩
  rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos hp,
    Int.cast_neg,Int.cast_neg,neg_mul,mul_div_cancel₀ _ hm']

theorem axis_rational {m : ℤ} (hm : m ≠ 0) (hb : m.natAbs ≤ B) (n : J → ℤ) :
    PositiveRational e X.coord B
      (fun t => A.Z.z ((integralSlope e n t:ℝ)/m)) := by
  refine ⟨m.natAbs,Int.natAbs_pos.mpr hm,hb,?_⟩
  intro t _ i
  dsimp only
  rw [A.axis]
  split
  · exact signed_denom hm _
  exact ⟨0,by simp⟩

theorem small_quotient {m : ℤ} (hm : m ≠ 0) (x : ℝ) : |x/m| ≤ |x| := by
  rw [abs_div]
  exact div_le_self (abs_nonneg x)
    (by exact_mod_cast (show (1:ℤ) ≤ |m| from abs_pos.mpr hm))

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
