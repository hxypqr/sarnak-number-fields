module

public import SarnakK.DetectKSample

/-!
# Heights of the structure constants

Take the first coefficient in each variable of the group
commutator of two generator flows. In the original chart this is
computed by two interpolations. Change tangent basis by the inverse
of the generator matrix.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Hecke Lifting Interpolation
open scoped Classical BigOperators commutatorElement

def tangentPrice (s r : ℕ) :=
  blendDen s * blendDen s + (commPrice s r + blendNorm s + blendNorm s + 1)

def bracketPrice (s r : ℕ) := inversePrice s r (tangentPrice s r) s

theorem bracketPrice_tower {s : ℕ} {u : ℕ → ℕ} (hu : TowerBound u) :
    TowerBound (fun n => bracketPrice s (u n)) := by
  have h : TowerBound (fun n => tangentPrice s (u n)) :=
    (TowerBound.const _).add ((((commPrice_tower hu).add (TowerBound.const _)).add
      (TowerBound.const _)).add (TowerBound.const _))
  exact inversePrice_tower hu h s

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M r : ℕ}

def tangent (X : PolynomialSpace e) (s : ℕ) (i j k : X.I) :=
  blend s 1 (fun n => blend s 1 (fun m =>
    X.coord ⁅(X.generator i)^n,(X.generator j)^m⁆ k))

namespace CentralData

variable (A : X.CentralData s M)

def structureConstant (i j : X.I) := A.firstEquiv.symm (X.tangent s i j)

include A in
theorem tangent_denom (hg : X.ExactGrid) (i j k : X.I) :
    Denom (blendDen s * blendDen s) (X.tangent s i j k) := by
  have hs : 1 ≤ s := (A.positive i).trans_le (A.bound _)
  let f (n m : ℕ) := X.coord ⁅(X.generator i)^n,(X.generator j)^m⁆ k
  have hv (n m : ℕ) (_ : 1 ≤ m) (_ : m ≤ s+1) : Cong 1 1 (f n m) (f n m) := by
    have hx := X.lattice.pow_mem (gen_mem hg i) n
    have hy := X.lattice.pow_mem (gen_mem hg j) m
    have hc : ⁅(X.generator i)^n,(X.generator j)^m⁆ ∈ X.lattice := by
      rw [commutatorElement_def]
      exact X.lattice.mul_mem (X.lattice.mul_mem (X.lattice.mul_mem hx hy)
        (X.lattice.inv_mem hx)) (X.lattice.inv_mem hy)
    obtain ⟨z,hz⟩ := (hg _).mp hc k
    exact Cong.same (a := z) (by simpa [f] using hz)
  have hh (n : ℕ) (_ : 1 ≤ n) (_ : n ≤ s+1) :
      Cong 1 (1*blendDen s) (blend s 1 (f n)) (blend s 1 (f n)) :=
    blend_cong hs (hv n)
  simpa only [one_mul,tangent,f] using denom_of_cong (blend_cong hs hh)

include A in
theorem tangent_bound (hr : Fintype.card X.I ≤ r) (hm : 2 ≤ M) (i j k : X.I) :
    |X.tangent s i j k| ≤ (M:ℝ)^commPrice s r * blendNorm s * blendNorm s := by
  have hs : 1 ≤ s := (A.positive i).trans_le (A.bound _)
  apply blend_bound (by positivity) hs
  intro n _ hn
  apply blend_bound (by positivity) hs
  intro m _ hm'
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ k).trans (A.comm_growth hr hm i j hn hm')

include A in
theorem tangent_rat (hg : X.ExactGrid) (hr : Fintype.card X.I ≤ r) (hm : 2 ≤ M)
    (i j k : X.I) : SmallRat (M^tangentPrice s r) (X.tangent s i j k) := by
  let E := commPrice s r + blendNorm s + blendNorm s
  have hh : (blendNorm s:ℝ) ≤ (M:ℝ)^blendNorm s := by exact_mod_cast exp_dom hm _
  have h : |X.tangent s i j k| ≤ ((M^E:ℕ):ℝ) := by
    unfold E
    rw [Nat.cast_pow,pow_add,pow_add]
    exact (A.tangent_bound hr hm i j k).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity)) hh (by positivity) (by positivity))
  refine (SmallRat.of_denom (Nat.mul_pos (blendDen_pos s) (blendDen_pos s)) (exp_dom hm _)
    (A.tangent_denom hg i j k) h).mono ?_
  rw [tangentPrice,pow_add M (blendDen s * blendDen s),pow_succ M E]
  refine Nat.mul_le_mul_left _ ?_
  have hp : 0 < M^E := pow_pos (by omega) _
  exact (show M^E + 1 ≤ M^E * 2 by omega).trans (Nat.mul_le_mul_left _ hm)

theorem structure_rat (hg : X.ExactGrid) (hr : Fintype.card X.I ≤ r) (hm : 2 ≤ M)
    (i j k : X.I) : ∃ q : ℚ, q.num.natAbs ≤ M^bracketPrice s r ∧
      q.den ≤ M^bracketPrice s r ∧ A.structureConstant i j k = q :=
  (A.inverse_rat hg hr hm (A.tangent_rat hg hr hm i j) k).rational

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
