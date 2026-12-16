module

public import SarnakK.SignBridgeHorizontal
public import SarnakK.TimeMultiplication

/-!
# Pullback of integral polynomials by number-field multiplication
-/

@[expose] public section
noncomputable section
namespace SarnakK.Horizontal
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open MvPolynomial

theorem totalDegree_linear {ι τ : Type*} (p : MvPolynomial ι ℤ)
    {g : ι → MvPolynomial τ ℤ} (hg : ∀ i, (g i).totalDegree ≤ 1) :
    (bind₁ g p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_
    (show (∑ i ∈ m.support, m i) ≤ p.totalDegree from
      Finset.le_sup (f := fun m : ι →₀ ℕ => m.sum fun _ k => k) hm))
  refine Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (m i) (hg i)

local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

def timeVariables (e : Coordinates K) (q : 𝓞 K) (i : J) : MvPolynomial J ℤ :=
  ∑ j, X j * C (e (q * timeBasis e j) i)

theorem timeVariables_degree (e : Coordinates K) (q : 𝓞 K) (i : J) :
    (timeVariables e q i).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X,totalDegree_C]

theorem timeVariables_eval (e : Coordinates K) (q : 𝓞 K) (x : V) (i : J) :
    eval₂Hom (Int.castRingHom ℝ) x (timeVariables e q i) = timeMul e q x i := by
  let b := Pi.basisFun ℝ J
  have h : timeMul e q x = ∑ j, x j • rawTime e (q * timeBasis e j) := by
    conv_lhs => rw [← b.sum_repr x,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    exact congrArg (fun z : V => x j • z)
      (b.constr_basis ℝ (fun k => rawTime e (q * timeBasis e k)) j)
  rw [h,timeVariables,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,eval₂Hom_C]
  change eval₂ _ x (X j) * _ = _
  rw [eval₂_X]
  rfl

def pull (e : Coordinates K) (q : 𝓞 K) (p : MvPolynomial J ℤ) : MvPolynomial J ℤ :=
  bind₁ (timeVariables e q) p

theorem pull_degree (e : Coordinates K) (q : 𝓞 K) (p : MvPolynomial J ℤ) :
    (pull e q p).totalDegree ≤ p.totalDegree :=
  totalDegree_linear p (timeVariables_degree e q)

theorem pull_eval (e : Coordinates K) (q : 𝓞 K) (p : MvPolynomial J ℤ) (x : V) :
    eval₂Hom (Int.castRingHom ℝ) x (pull e q p) =
      eval₂Hom (Int.castRingHom ℝ) (timeMul e q x) p := by
  rw [pull,eval₂Hom_bind₁]
  exact eval₂Hom_congr rfl (funext (timeVariables_eval e q x)) rfl

end SarnakK.Horizontal
