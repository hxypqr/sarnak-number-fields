module

public import SarnakK.DetectKInitial
public import SarnakK.DetectKFrozen

/-! # A bounded period for every short logarithmic direction -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}


open OneParameter

def initialPeriodCost (s : ℕ) := pointCost s * speedCost s + 1

theorem initialPeriodCost_pos (s : ℕ) : 0 < initialPeriodCost s := Nat.succ_pos _

theorem Control.initial_period {ψ : X.G → ℂ} {m : ℤ}
    (h : Control A B) (ht : Test A B ψ m) (hp : B ≤ P)
    {v : X.I → ℤ} (hv : Short.size P v) :
    ∃ q : ℕ, 0 < q ∧ q ≤ P^initialPeriodCost s ∧ ∀ x : X.G,
      ψ (x*(model A).log.symm ((q:ℝ) • Short.row v)) = ψ x := by
  let y := (model A).log.symm (Short.row v)
  have hy : X.lieCoord s y = Short.row v := by
    rw [← model_log A]
    exact (model A).log.apply_symm_apply _
  have hp' := h.pos.trans_le hp
  have hv' := (h.mono hp).inverse (x := y) (by rw [hy]; exact ShortVector.integer hp' hv)
  have hpow : P ≤ P^pointCost s := Nat.le_self_pow (pow_pos (inverse_pos s) s).ne' _
  obtain ⟨D,hD,hD',hcoeff⟩ := (h.mono (hp.trans hpow)).coefficients hv'
  obtain ⟨p,hp₀,hp₁,ht'⟩ := ht.lattice
  refine ⟨D*p,Nat.mul_pos hD hp₀,?_,?_⟩
  · rw [initialPeriodCost,pow_succ,pow_mul]
    exact Nat.mul_le_mul hD' (hp₁.trans hp)
  intro x
  have he : (model A).log.symm ((↑(D*p) : ℝ) • Short.row v) = A.flow y (↑(D*p):ℝ) := by
    rw [Equiv.symm_apply_eq,model_log,A.lie_flow,hy]
  rw [he]
  apply ht'
  intro i
  rw [A.flow_coord,eval_range ((A.power_degree y i).trans (A.bound i))]
  apply IntegerMultiple.sum
  intro j hj
  obtain ⟨a,ha⟩ := (hcoeff i j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).2
  cases j with
  | zero =>
    rw [pow_zero,mul_one,Polynomial.coeff_zero_eq_eval_zero,A.power_zero]
    exact IntegerMultiple.zero _
  | succ j =>
    refine ⟨a * ((D*p:ℕ):ℤ)^j,?_⟩
    rw [pow_succ,Int.cast_mul,Int.cast_pow,Int.cast_natCast,← ha,Nat.cast_mul]
    ring

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
