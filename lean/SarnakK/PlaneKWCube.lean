module

public import SarnakK.PlaneKWInduction

/-!
# Weyl inversion on an integral coordinate cube
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open NumberField OrdinaryLaw Filter
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)

open Weyl SimLift MvPolynomial

theorem cube_weyl (e : Coordinates K) (s : ℕ) : CubeWeyl e s := by
  obtain ⟨p,h⟩ := weighted_weyl e s
  refine ⟨10*p,?_⟩
  filter_upwards [(tendsto_pow_atTop (by decide : 10 ≠ 0)).eventually h,
    eventually_ge_atTop 1] with D hD hd
  intro L P hl hp hb
  have hw : Slow e s L (D^10) (fun _ => 1) := by
    refine ⟨fun _ => (norm_one).le,1,by decide,one_le_pow₀ hd,?_⟩
    intro x y _ _ _
    rw [sub_self,norm_zero]
    positivity
  have he : mean e L (signal e P (fun _ => 1)) =
      𝔼 t : ↥(cube e L), (Circle.exp (2*Real.pi*eval (rawTime e t.val) P):ℂ) := by
    simp only [mean,signal,one_mul,wave,Finset.expect_eq_sum_div_card,
      Fintype.card_coe,Finset.card_univ]
    rw [Finset.sum_subtype (cube e L) (fun _ => Iff.rfl)]
  rw [pow_mul] at hl ⊢
  rw [← he] at hb
  obtain ⟨N,Q,hN,hN',hQ,hg⟩ := hD hl hp hw hb
  refine ⟨N,Q,hN,hN',hQ,?_⟩
  intro x hx
  rw [← realPoly_eval]
  exact hg x hx

end SarnakK.PrimeTransfer.MarkGraph
