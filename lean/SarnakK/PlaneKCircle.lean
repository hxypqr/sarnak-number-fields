module

public import SarnakK.PlaneKEdges

/-!
# The abelian part of the single-centre case

In this branch the entire observable is a scalar multiple of one
polynomial phase. No approximation by Fourier sums is needed here.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

open Malcev OrdinaryLaw

variable {p : Presentation} {M : Realization p} {s D : ℕ} {j : Fin p.dim} {l : ℤ}
    {F : Space p.dim → ℂ}

theorem circle_dimension (hm : NilSize M s D) (hj : ∀ i, i ≤ j)
    (hc : SingleCenter M j) (hab : ∀ x y : M.G, Commute x y) : p.dim = 1 := by
  have hz : j.val = 0 := by
    by_contra h
    let i : Fin p.dim := ⟨0,by omega⟩
    have hi : i < j := show 0 < j.val by omega
    have hh := hc (M.gen i) (hab _) i hi
    rw [hm.gen,Pi.single_eq_same] at hh
    exact one_ne_zero hh
  have ht : p.dim-1 ≤ j.val := hj ⟨p.dim-1,by omega⟩
  omega

theorem circle_scalar (hm : NilSize M s D) (hd : p.dim = 1)
    (ht : ∀ x t, F (M.law.coord (x*M.law.axis j t)) =
      fourier l (t : AddCircle (1:ℝ)) * F (M.law.coord x))
    (v : Space p.dim) :
    F v = F 0 * (Circle.exp (2 * Real.pi * ((l:ℝ) * v j)):ℂ) := by
  have he : M.law.coord (M.law.axis j (v j)) = v := by
    rw [M.law.coord_axis]
    funext i
    have hij : i = j := Fin.ext (by omega)
    rw [hij,Pi.single_eq_same]
  have h := ht 1 (v j)
  rw [one_mul,he,hm.identity] at h
  rw [h,mul_comm,fourier_coe_apply,Circle.coe_exp]
  congr 2
  push_cast
  ring

/-- The phase identity is in radians. The denominator is measured
before multiplying by two pi. -/
def ScalarRow (e : Coordinates K) (z : 𝓞 K) (I : Set (𝓞 K))
    (P : MvPolynomial J ℝ) (l : ℤ) (H : ℝ) (E : ℕ) (W : J → ℝ) : Prop :=
  ∃ (m : ℕ) (p : MvPolynomial J ℤ) (a : 𝓞 K → ℝ), 0 < m ∧ m ≤ E ∧
    (∀ n ∈ I, ∀ y ∈ I, |a y - a n| ≤ (E:ℝ)/H * ‖arch K y - arch K n‖) ∧
    ∀ n ∈ I, 2 * Real.pi * ((l:ℝ) * MvPolynomial.eval (rawTime e n) P) =
      2 * Real.pi * ((MvPolynomial.eval (e n) p:ℝ) / m) +
        (∑ j, W j * logCoord (atCentre z n) j) + a n

theorem ScalarRow.phase {e : Coordinates K} {z : 𝓞 K} {I : Set (𝓞 K)}
    {g : Fin p.dim → MvPolynomial J ℝ} {H : ℝ} {E : ℕ} {W : J → ℝ}
    (h : ScalarRow e z I (g j) l H E W) (hm : NilSize M s D)
    (hd : p.dim = 1) (hf : p.chart.Observable p.L F)
    (ht : ∀ x t, F (M.law.coord (x*M.law.axis j t)) =
      fourier l (t : AddCircle (1:ℝ)) * F (M.law.coord x)) :
    PhaseApprox e z I (fun n => F (coords g (rawTime e n))) H E W := by
  obtain ⟨m,Q,a,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨m,Q,F 0,a,h₁,h₂,hf.unit _,h₃,?_⟩
  intro n hn
  dsimp only
  rw [circle_scalar hm hd ht]
  change F 0 * (Circle.exp (2 * Real.pi * ((l:ℝ) * MvPolynomial.eval (rawTime e n) (g j))):ℂ) = _
  rw [h₄ n hn,Circle.exp_add,Circle.exp_add,Circle.coe_mul,Circle.coe_mul,rationalWave,localWave]
  ring

end SarnakK.PrimeTransfer.ArchPeriod
