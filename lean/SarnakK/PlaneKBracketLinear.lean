module

public import SarnakK.PlaneKBracketChart
public import SarnakK.PlaneKBracketLift

/-!
# Linearizing a locally additive torus map in logarithmic coordinates
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}

def scale (k : ℕ) : ℝ := 1/(32*9^k)

theorem scale_small (k : ℕ) : scale k ≤ 1/4 := by
  rw [scale,div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 9) (n := k)]

theorem scale_cost (k : ℕ) : 9^k * scale k = 1/4/8 := by
  rw [scale]
  field_simp
  ring

theorem lattice_linear {Λ : AddSubgroup (V k)} (hΛ : Lattice.LocFinite Λ)
    (f : V k → Target d) (h : Lattice.Local f Λ (1/4/8)) :
    ∃ L : V k →ₗ[ℝ] V d, ∀ x ∈ Λ, ‖x‖ ≤ scale k → phases d (L x) = f x := by
  obtain ⟨P⟩ := hΛ.frame
  choose w hw using fun i => phases_onto d (f (P.gen i))
  let L : V k →ₗ[ℝ] V d := ∑ i, (P.coord i).smulRight (w i)
  refine ⟨L,fun x hx hs => ?_⟩
  obtain ⟨m,hm,he,hb⟩ := P.expand _ hx
  have hp : ∑ i, ‖m i • P.gen i‖ ≤ 1/4/8 := hb.trans
    ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (9:ℝ)^k)).trans_eq (scale_cost k))
  have hh := h.expansion P.mem hp
  rw [← he] at hh
  rw [hh]
  simp only [L,LinearMap.sum_apply,LinearMap.smulRight_apply,hm,
    Int.cast_smul_eq_zsmul,map_sum,map_zsmul,hw]

variable {S : Finset (AddChar (ZMod M) ℂ)} (C : Lattice.Chart S k)

theorem chart_linear (f : ZMod M → Target d)
    (h : ∀ x ∈ bohr S (1/4), ∀ y ∈ bohr S (1/4),
      x+y ∈ bohr S (1/4) → f (x+y) = f x + f y) :
    ∃ L : V k →ₗ[ℝ] V d, ∀ x : ZMod M, ‖C.log x‖ ≤ scale k → phases d (L (C.log x)) = f x := by
  have hf : Lattice.Local (f ∘ C.eval) C.lattice (1/4/8) := by
    intro x hx y hy h₁ h₂ h₃
    simp only [Function.comp_apply]
    rw [C.add x hx y hy]
    apply h _ (C.bounded_eval le_rfl hx h₁) _ (C.bounded_eval le_rfl hy h₂)
    rw [← C.add x hx y hy]
    exact C.bounded_eval le_rfl (C.lattice.add_mem hx hy) h₃
  obtain ⟨L,hL⟩ := lattice_linear C.finite _ hf
  exact ⟨L,fun x hx => (hL _ (C.mem x) hx).trans (congrArg f (C.proj x))⟩

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
