module

public import SarnakK.DetectKNearest

/-!
# Smooth, integral and kernel factors in degree one
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic
open MeasureTheory AddCircle Vertical
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {M L B r : ℕ} (A : X.CentralData 1 M)


variable {A} {g : 𝓞 K → X.G} {ψ : X.G → ℂ} {m : ℤ}

theorem linear_factors (h : CentralSignal A L g ψ m) (hg : X.ExactGrid)
    (hM : 4 ≤ M) (hr : Fintype.card X.I ≤ r) (hL : 0 < L)
    (hb : 2*(budget M r * budget M r) ≤ B) : factors A L B g := by
  obtain ⟨k,hk,hk',hs⟩ := resonant_row h hg hM hr hL
  have hj : k A.j ≠ 0 := hk ▸ h.nonzero
  have hm : (m:ℝ) ≠ 0 := Int.cast_ne_zero.mpr h.nonzero
  have hp : 0 < budget M r := lt_of_lt_of_le (by omega) (budget_ge _)
  have hb' : 2*budget M r ≤ B :=
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hp)).trans hb
  have hm' : m.natAbs ≤ B := by
    rw [← hk]
    exact (hk' A.j).trans (by omega)
  choose n hn using hs
  let u (t : 𝓞 K) := (integralSlope e n t:ℝ)/m
  let v (t : 𝓞 K) := (form k (X.coord (g t)) - (integralSlope e n t:ℝ))/m
  have hu (x y) : u (x+y) = u x + u y := by
    unfold u
    rw [integralSlope_add,Int.cast_add,add_div]
  have hv (x y) : v (x+y) = v x + v y := by
    unfold v
    rw [A.linear_path h.path h.initial,map_add,integralSlope_add,Int.cast_add]
    ring
  have hx (i : Fin (Module.finrank ℚ K)) :
      |v (timeBasis e i)| ≤ (B:ℝ)/L := by
    unfold v
    rw [integralSlope_basis]
    exact (small_quotient h.nonzero _).trans ((hn i).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hb') (by positivity)))
  let ε (t : 𝓞 K) := A.Z.z (v t)
  let γ (t : 𝓞 K) := A.Z.z (u t)
  let f (t : 𝓞 K) := (ε t)⁻¹ * g t * (γ t)⁻¹
  have hε : ε ∈ X.paths := A.axis_path hv
  have hγ : γ ∈ X.paths := A.axis_path hu
  have hf : f ∈ X.paths := X.paths.mul_mem (X.paths.mul_mem (X.paths.inv_mem hε) h.path)
    (X.paths.inv_mem hγ)
  have h₁ : ε 0 = 1 := by simp [ε,v,h.initial,A.law.zero,integralSlope,A.Z.zero]
  have h₂ : γ 0 = 1 := by simp [γ,u,integralSlope,A.Z.zero]
  refine ⟨A.wall k,A.wall_trivial hj,(A.wall_height hj hp hk').mono hb,
    ε,hε,f,hf,γ,hγ,h₁,?_,h₂,A.axis_smooth hv hx,A.axis_rational h.nonzero hm' n,?_,?_⟩
  · simp only [f,h.initial,h₁,h₂,inv_one,one_mul]
  · intro t
    change form k (X.coord (f t)) = 0
    unfold f ε γ
    rw [A.linear_coord,A.linear_coord,A.linear_inv,A.linear_inv,A.axis_single,A.axis_single,
      map_add,map_add,map_neg,map_neg,form_single,form_single,hk]
    unfold u v
    field_simp
    ring
  intro t
  simp only [f,← mul_assoc,mul_inv_cancel,inv_mul_cancel_right,one_mul]

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
