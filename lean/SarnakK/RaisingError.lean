module

public import SarnakK.MarkedJensen

/-!
# Removing the large diagonal in a raising step

The off-diagonal expression subtracts the entire diagonal of the pushed
test. Its distance to the energy of the lowered test involves the much
smaller pullback diagonal. A bound for each pullback and the largest
prime weight controls this error.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

def offDiagonalEnergy (P : Finset (𝓞 K)) (A : Test) : ℝ :=
  testEnergy (averagePush P A) -
    ∑ p ∈ P, primeWeight P p ^ 2 * (OrdinaryLaw.mass p * testEnergy A)

variable {P : Finset (𝓞 K)} (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    {A : 𝓞 K → ℂ} (ha : (Function.support A).Finite)

include hp hi ha in
theorem diagonal_remainder :
    testEnergy (lower P A) - offDiagonalEnergy P A =
      ∑ p ∈ P, primeWeight P p ^ 2 * testEnergy (primePull p A) := by
  have h := push_energy_difference P hp hi A ha
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  unfold offDiagonalEnergy
  linarith only [h]

include hp hi ha in
theorem offDiagonal_error (hne : P.Nonempty) {w G : ℝ}
    (hw : ∀ p ∈ P, primeWeight P p ≤ w)
    (hg : ∀ p ∈ P, testEnergy (primePull p A) ≤ G) :
    |testEnergy (lower P A) - offDiagonalEnergy P A| ≤ w * G := by
  rw [diagonal_remainder hp hi ha, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (testEnergy_nonneg _))]
  calc
    _ ≤ ∑ p ∈ P, primeWeight P p * (w * G) := by
      refine Finset.sum_le_sum fun p h => ?_
      have h0 := primeWeight_nonneg P p
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hw p h) (hg p h)
        (testEnergy_nonneg _) (h0.trans (hw p h))) h0
    _ = _ := by rw [← Finset.sum_mul, primeWeight_sum hne hp, one_mul]

include hp hi ha in
theorem raise_of_offDiagonal (hne : P.Nonempty) {w G e t q ε : ℝ}
    (hw : ∀ p ∈ P, primeWeight P p ≤ w)
    (hg : ∀ p ∈ P, testEnergy (primePull p A) ≤ G)
    {C : Test} (hc : (Function.support C).Finite)
    (henergy : |testEnergy C - offDiagonalEnergy P A| + w * G ≤ e)
    (hfirst : |testCross (averagePush P A) C - testEnergy C| ≤ e)
    (hmark : testCross C (orderedMass P 1 * C) ≤ testEnergy C + e)
    (he : 5 * e ≤ ε ^ 2) (hε : 0 ≤ ε) (hsmall : 100 * ε ≤ t * q)
    {W : ℕ → Set Test} {j : ℕ}
    (down : ∀ r : ℝ, q / 3 ≤ r → r⁻¹ • lower P A ∈ W (j - 1))
    (up : ∀ r : ℝ, q / 3 ≤ r → r⁻¹ • C ∈ W (j + 1))
    (difference : ∀ r : ℝ, q / 3 ≤ r → r⁻¹ • (A - t • lower P C) ∈ W j) :
    Nonempty (RaiseTest P W j A t q) := by
  have herr := offDiagonal_error hp hi ha hne hw hg
  have hclose : |testEnergy C - testEnergy (lower P A)| ≤ e := by
    have h := abs_sub_le (testEnergy C) (offDiagonalEnergy P A) (testEnergy (lower P A))
    rw [abs_sub_comm (offDiagonalEnergy P A)] at h
    exact h.trans ((add_le_add le_rfl herr).trans henergy)
  have hx := raising_of_marked_moments hne hp A C ha hc hclose hfirst hmark
  exact ⟨⟨C,hc,ε,hε,hsmall,hx.trans he,down,up,difference⟩⟩

end SarnakK.PrimeTransfer
