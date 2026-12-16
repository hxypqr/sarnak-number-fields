module

public import SarnakK.DetectKRat

/-!
# Heights of first-kind coordinates of the lattice generators

In the original chart, the tangent of a real generator line at zero
is the first interpolation coefficient of its integral powers. Thus
the denominator depends only on the filtration degree.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Lifting Interpolation PowerPath Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M r : ℕ}

def sampleRange (s : ℕ) := (Finset.range (s+2)).sup (growth s)

def columnPrice (s r : ℕ) := blendDen s + (lawExponent s r * sampleRange s + blendNorm s + 1)

theorem columnPrice_tower {u : ℕ → ℕ} (hu : TowerBound u) :
    TowerBound (fun n => columnPrice s (u n)) := by
  have h : TowerBound (fun n => lawExponent s (u n)) :=
    (((TowerBound.const s).mul (hu.add hu)).add (TowerBound.const 2)).add (TowerBound.const s)
  exact (TowerBound.const _).add (((h.mul (TowerBound.const _)).add (TowerBound.const _)).add
    (TowerBound.const _))

def columns (X : PolynomialSpace e) (s : ℕ) : (X.I → ℝ) →ₗ[ℝ] (X.I → ℝ) where
  toFun v := ∑ i, v i • X.lieCoord s (X.generator i)
  map_add' v w := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,
    Finset.smul_sum]

theorem columns_apply (X : PolynomialSpace e) (s : ℕ) (v : X.I → ℝ) (i : X.I) :
    X.columns s v i = ∑ j, v j * X.lieCoord s (X.generator j) i := by
  simp only [columns,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

namespace CentralData

variable (A : X.CentralData s M)

include A in
theorem column_denom (hg : X.ExactGrid) (i j : X.I) :
    Denom (blendDen s) (X.lieCoord s (X.generator j) i) := by
  have hs : 1 ≤ s := (A.positive j).trans_le (A.bound _)
  have hv (n : ℕ) (_ : 1 ≤ n) (_ : n ≤ s+1) :
      Cong 1 1 (X.coord ((X.generator j)^n) i) (X.coord ((X.generator j)^n) i) := by
    obtain ⟨z,hz⟩ := (hg _).mp (X.lattice.pow_mem (gen_mem hg j) n) i
    exact Cong.same (a := z) (by simpa using hz)
  simpa only [one_mul,lieCoord] using denom_of_cong (blend_cong hs hv)

include A in
theorem column_norm (hr : Fintype.card X.I ≤ r) (hm : 2 ≤ M) (i j : X.I) :
    |X.lieCoord s (X.generator j) i| ≤
      (M:ℝ)^(lawExponent s r * sampleRange s) * blendNorm s := by
  have hs : 1 ≤ s := (A.positive j).trans_le (A.bound _)
  rw [pow_mul]
  apply blend_bound (by positivity) hs
  intro n _ hn
  rw [← Real.norm_eq_abs]
  have h₁ : 1 ≤ (M:ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  exact (norm_le_pi_norm _ i).trans ((A.gen_growth hr hm j n).trans
    (pow_le_pow_right₀ (one_le_pow₀ h₁)
      (Finset.le_sup (f := PowerPath.growth s) (Finset.mem_range.mpr (show n < s+2 by omega)))))

include A in
theorem column_rat (hg : X.ExactGrid) (hr : Fintype.card X.I ≤ r) (hm : 2 ≤ M)
    (i j : X.I) : SmallRat (M^columnPrice s r) (X.lieCoord s (X.generator j) i) := by
  let E := lawExponent s r * sampleRange s + blendNorm s
  have h : |X.lieCoord s (X.generator j) i| ≤ ((M^E:ℕ):ℝ) := by
    unfold E
    rw [Nat.cast_pow,pow_add]
    exact (A.column_norm hr hm i j).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast exp_dom hm (blendNorm s)) (by positivity))
  refine (SmallRat.of_denom (blendDen_pos s) (exp_dom hm _) (A.column_denom hg i j) h).mono ?_
  rw [columnPrice,pow_add M (blendDen s),pow_succ M E]
  refine Nat.mul_le_mul_left _ ?_
  have hp : 0 < M^E := pow_pos (by omega) _
  exact (show M^E + 1 ≤ M^E * 2 by omega).trans (Nat.mul_le_mul_left _ hm)

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
