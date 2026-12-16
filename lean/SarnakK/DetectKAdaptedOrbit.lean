module

public import SarnakK.DetectKOrbitCharacter

/-! # A scalar phase from an adapted central signal in a commutative group -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic
open MeasureTheory AddCircle Vertical
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L B P r : ℕ} (A : X.CentralData s M)
local notation "dK" => Module.finrank ℚ K
local notation "𝕋" => AddCircle (1:ℝ)

variable (hc : ∀ x y : X.G, Commute x y)

include hc

variable {g : 𝓞 K → X.G} {F : X.G ⧸ X.lattice → ℂ} {m : ℤ} {hg : X.ExactGrid}

theorem abelian_metric (hg : X.ExactGrid) (x y : X.G) :
    (A.secondGauge hg).δ x y ≤ ‖A.firstKind x - A.firstKind y‖ := by
  refine ((A.secondGauge hg).delta_le x y).trans_eq ?_
  change ‖(A.chart hg).symm (x*y⁻¹)‖ = _
  rw [A.second_first hc,A.first_sub hc]

theorem abelian_quotient (hg : X.ExactGrid) (x y : X.G) :
    A.secondQuotient hg x y ≤ ‖A.firstKind x - A.firstKind y‖ := by
  refine le_trans ?_ (A.abelian_metric hc hg x y)
  refine csInf_le ⟨0,?_⟩ ⟨x,y,rfl,rfl,rfl⟩
  rintro _ ⟨a,b,_,_,rfl⟩
  let _ := (A.secondGauge hg).metric
  exact dist_nonneg (x := a) (y := b)

variable {A} (h : AdaptedSignal A hg L P g F m)

include h

theorem observable : Good P (fun v => F (A.chart hg v)) := by
  constructor
  · intro i x n
    rw [A.chart_plus hc]
    apply congrArg F
    apply QuotientGroup.eq.mpr
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one,Subgroup.inv_mem_iff]
    apply (A.chart_grid hg _).mpr
    intro j
    rw [Pi.single_apply]
    split
    · exact ⟨n,rfl⟩
    exact ⟨0,by simp⟩
  intro x y
  refine (h.lip _ _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  simpa only [A.first_chart hc] using
    A.abelian_quotient hc hg (A.chart hg x) (A.chart hg y)

theorem observable_axis : Axis A.j m (fun v => F (A.chart hg v)) := by
  intro x t
  dsimp only
  rw [add_comm,A.chart_plus hc,A.chart_axis hc,h.character]

open Central

theorem abelian_row (hP : 4 ≤ P) (hL : 0 < L) (hr : Fintype.card X.I ≤ r) :
    ∃ k : X.I → ℤ, k A.j ≠ 0 ∧ (∀ i, (k i).natAbs ≤ budget P r) ∧
      Weyl.Large e L (budget P r) (fun t => form k (A.firstKind (g t))) := by
  let _ : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let u (z : Fin dK → Fin L) := A.firstKind (g (e.symm (gridPoint z)))
  have he (x : X.G) : A.chart hg (A.firstKind x) = x := by
    rw [← A.second_first hc hg,Equiv.apply_symm_apply]
  have h₀ : (P:ℝ)⁻¹ ≤ ‖𝔼 z, F (A.chart hg (u z))‖ := by
    simp only [u,he]
    have hh := h.mean
    rw [← cube_average] at hh
    exact hh
  exact orbit_character u hP (observable hc h) (fun _ => h.unit _) (observable_axis hc h)
    h.nonzero h₀ hr

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
