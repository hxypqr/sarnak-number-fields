module

public import SarnakK.DetectKPrimitive

/-!
# Recover a polynomial on the ring of integers from its first differences

Use one primitive per basis direction. Its discrepancy with the original
function is constant along that direction, including negative shifts.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Malcev.Terms OrdinaryLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {d : ℕ} {f g : 𝓞 K → ℝ}
local notation "J" => Fin (Module.finrank ℚ K)

def projectTime (e : Coordinates K) (S : Finset J) : 𝓞 K →+ 𝓞 K where
  toFun t := ∑ j ∈ S, (e t j) • timeBasis e j
  map_zero' := by simp
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]

theorem projectTime_full (e : Coordinates K) (t : 𝓞 K) : projectTime e Finset.univ t = t := by
  apply e.injective
  funext j
  simp only [projectTime,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum,map_zsmul,
    Finset.sum_apply,timeBasis,AddEquiv.apply_symm_apply,
    Pi.smul_apply,Pi.single_apply,smul_ite,smul_zero]
  simp

theorem projectTime_more (e : Coordinates K) (t : 𝓞 K) (j : J) (S : Finset J) (hj : j ∉ S) :
    projectTime e (insert j S) t = projectTime e S t + (e t j) • timeBasis e j := by
  simp only [projectTime,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Finset.sum_insert hj,add_comm]

theorem project_spans (S : Finset J) (hf : (monomials e d).Spans f) :
    (monomials e d).Spans (fun x => f (projectTime e S x)) := by
  simpa only [zero_add] using hf.affine (projectTime e S) 0

theorem recover_spans
    (h : ∀ j, (monomials e d).Spans (fun x => f (x+timeBasis e j) - f x)) :
    (monomials e (d+1)).Spans f := by
  suffices ∀ S : Finset J, (monomials e (d+1)).Spans (fun x => f (projectTime e S x)) by
    simpa only [projectTime_full] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simpa only [projectTime,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Finset.sum_empty] using
      monomial_constant e (d+1) (f 0)
  | @insert j S hj ih =>
    obtain ⟨F,hF,he⟩ := primitive j (h j)
    have hp : Function.Periodic (fun x => f x - F x) (timeBasis e j) := by
      intro x
      dsimp only
      linarith only [he x]
    have hx (x : 𝓞 K) : f (projectTime e (insert j S) x) =
        (f (projectTime e S x) - F (projectTime e S x)) + F (projectTime e (insert j S) x) := by
      rw [projectTime_more e x j S hj]
      exact sub_eq_iff_eq_add.mp (hp.zsmul (e x j) (projectTime e S x))
    simp only [hx]
    exact (minus_spans ih (project_spans S hF)).plus (project_spans _ hF)

theorem recover_constant (h : ∀ a x, f (x+a) - f x = 0) :
    (monomials e 0).Spans f := by
  have he (x : 𝓞 K) : f x = f 0 := by simpa only [zero_add] using sub_eq_zero.mp (h x 0)
  rw [show f = (fun _ => f 0) from funext he]
  exact monomial_constant _ _ _

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
