module

public import SarnakK.PrimeFibre

/-!
# Separating the homogeneous eigenvalues on a closed walk

Work inside a finite extension containing the conjugates. A product of
d conjugates has absolute norm equal to the original absolute norm
raised to d times the relative extension degree. All d factors are
allowed to repeat. Distinct absolute norms separate every monomial.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Closure
open scoped NumberField BigOperators

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsScalarTower ℚ K L]

def monomialValue {d : ℕ} (σ : Fin d → L ≃ₐ[ℚ] L) (x : 𝓞 K) : L :=
  ∏ j, σ j (algebraMap K L (x : K))

theorem norm_monomial {d : ℕ} (σ : Fin d → L ≃ₐ[ℚ] L) (x : 𝓞 K) :
    |Algebra.norm ℚ (monomialValue σ x)| =
      (Ideal.absNorm (Ideal.span {x}) : ℚ) ^ (Module.finrank K L * d) := by
  have hx : |Algebra.norm ℚ (x : K)| = (Ideal.absNorm (Ideal.span {x}) : ℚ) := by
    rw [Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, ← Int.cast_abs,
      ← Int.natCast_natAbs, Int.cast_natCast]
  have hnorm (j : Fin d) :
      Algebra.norm ℚ (σ j (algebraMap K L (x : K))) =
        Algebra.norm ℚ (x : K) ^ Module.finrank K L := by
    rw [Algebra.norm_eq_of_algEquiv, ← Algebra.norm_norm (S := K),
      Algebra.norm_algebraMap, map_pow]
  unfold monomialValue
  rw [map_prod]
  simp only [hnorm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    abs_pow, hx, pow_mul]

theorem monomial_ne {d : ℕ} (hd : 0 < d) (σ τ : Fin d → L ≃ₐ[ℚ] L) {R S : 𝓞 K}
    (hne : Ideal.absNorm (Ideal.span {R}) ≠ Ideal.absNorm (Ideal.span {S})) :
    monomialValue σ R ≠ monomialValue τ S := by
  intro he
  have heq := congrArg (fun x : L => |Algebra.norm ℚ x|) he
  change |Algebra.norm ℚ (monomialValue σ R)| = |Algebra.norm ℚ (monomialValue τ S)| at heq
  rw [norm_monomial, norm_monomial] at heq
  have hp : 0 < Module.finrank K L * d := Nat.mul_pos Module.finrank_pos hd
  have hnat : Ideal.absNorm (Ideal.span {R}) ^ (Module.finrank K L * d) =
      Ideal.absNorm (Ideal.span {S}) ^ (Module.finrank K L * d) := by exact_mod_cast heq
  exact hne ((Nat.pow_left_inj hp.ne').mp hnat)

/-- In a simultaneous system of monomial coordinates the difference
operator has zero kernel. Only injectivity of the coordinates is used. -/
theorem closed_injective {d : ℕ} (hd : 0 < d) {ι X : Type} [AddCommGroup X]
    (A : 𝓞 K → X →+ X) (u : X → ι → L) (hu : Function.Injective u)
    (σ : ι → Fin d → L ≃ₐ[ℚ] L)
    (hA : ∀ a x i, u (A a x) i = monomialValue (σ i) a * u x i)
    {R S : 𝓞 K} (hne : Ideal.absNorm (Ideal.span {R}) ≠ Ideal.absNorm (Ideal.span {S})) :
    Function.Injective (fun x => A R x - A S x) := by
  intro x y he
  change A R x - A S x = A R y - A S y at he
  have hz : A R (x-y) = A S (x-y) := by
    rw [map_sub, map_sub]
    calc
      A R x - A R y = (A R x - A S x) - (A R y - A S y) + (A S x - A S y) := by abel
      _ = _ := by rw [he, sub_self, zero_add]
  have hw : A R 0 = A S 0 := by rw [map_zero, map_zero]
  apply sub_eq_zero.mp
  apply hu
  funext i
  have hzero (z : X) (h : A R z = A S z) : u z i = 0 := by
    have h' := congrArg (fun w => u w i) h
    change u (A R z) i = u (A S z) i at h'
    rw [hA, hA] at h'
    have heq := sub_eq_zero.mpr h'
    rw [← sub_mul] at heq
    exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr (monomial_ne hd (σ i) (σ i) hne))
  exact (hzero _ hz).trans (hzero _ hw).symm

end SarnakK.Closure
