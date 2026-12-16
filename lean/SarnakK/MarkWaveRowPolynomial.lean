module

public import SarnakK.MarkWaveGradedMatrix
public import SarnakK.MarkWavePulledLaws

/-!
# Rational matrix rows as filtered polynomials
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open Matrix MvPolynomial
open scoped Classical BigOperators

variable {I J : Type} [Fintype J] {A : Matrix I J ℚ} {b s : ℕ}
    {w : I → ℕ} {v : J → ℕ}

def rowPoly (A : Matrix I J ℚ) (i : I) :=
  ∑ j, monomial (Finsupp.single j 1) (A i j)

theorem rowPoly_eval (A : Matrix I J ℚ) (x : J → ℝ) (i : I) :
    (rowPoly A i).eval₂ (algebraMap ℚ ℝ) x = (realRows A *ᵥ x) i := by
  rw [rowPoly,eval₂_sum,mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval₂_monomial,Finsupp.prod_single_index (by simp),pow_one]
  rfl

theorem rowPoly_coeff (A : Matrix I J ℚ) (i : I) (j : J) :
    (rowPoly A i).coeff (Finsupp.single j 1) = A i j := by
  rw [rowPoly,coeff_sum,Finset.sum_eq_single j,coeff_monomial,ite_eq_left rfl]
  · intro k _ hkj
    rw [coeff_monomial,ite_eq_right]
    exact fun he => hkj (Finsupp.single_left_injective (by decide : (1:ℕ) ≠ 0) he)
  simp

theorem rowPoly_support {i : I} {m : J →₀ ℕ} (hm : m ∈ (rowPoly A i).support) :
    ∃ j, m = Finsupp.single j 1 ∧ A i j ≠ 0 := by
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp (support_sum hm)
  have he : m = Finsupp.single j 1 := Finset.mem_singleton.mp (support_monomial_subset hj)
  refine ⟨j,he,?_⟩
  rwa [mem_support_iff,he,rowPoly_coeff] at hm

theorem rowPoly_weight (h : GradedMatrix w v A) (i : I) :
    weightedTotalDegree v (rowPoly A i) ≤ w i := by
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨j,rfl,hj⟩ := rowPoly_support hm
  rw [Finsupp.weight_single,one_smul]
  exact le_of_not_gt fun he => hj (h i j he)

theorem rowPoly_size (h : MatrixSize b A) (hb : 0 < b) (hs : 0 < s) (i : I) :
    PolySize s b (rowPoly A i) := by
  have hm (m) : ((rowPoly A i).coeff m).num.natAbs ≤ b ∧ ((rowPoly A i).coeff m).den ≤ b := by
    by_cases hh : m ∈ (rowPoly A i).support
    · obtain ⟨j,rfl,_⟩ := rowPoly_support hh
      rw [rowPoly_coeff]
      exact h i j
    have he : (rowPoly A i).coeff m = 0 := by simpa [mem_support_iff] using hh
    simpa [he] using (show 1 ≤ b from hb)
  refine ⟨Finset.sup_le ?_,fun m => (hm m).1,fun m => (hm m).2⟩
  intro m hh
  obtain ⟨j,rfl,_⟩ := rowPoly_support hh
  rw [Finsupp.sum_single_index (by simp)]
  exact hs

end SarnakK.PrimeTransfer.MarkWave
