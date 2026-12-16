module

public import SarnakK.DetectKKernel

/-! # Smooth and rational corrections in a maximal active coordinate -/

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



variable {i : X.I} {m : ℤ} {q : ℕ} {u : 𝓞 K → ℝ}

theorem divided_path (hu : (Terms.monomials e (X.degree i)).Spans u)
    (hc : ∀ x y : X.G, Commute x y) (m : ℤ) :
    A.GroupPolynomial (fun t => A.ray i (u t/m)) := by
  apply A.ray_path hc
  simpa only [div_eq_inv_mul] using hu.scalar (m:ℝ)⁻¹

theorem ray_zero (i : X.I) : A.ray i 0 = 1 := A.flow_zero _

theorem divided_rational (hc : ∀ x y : X.G, Commute x y) (hg : X.ExactGrid)
    (i : X.I) (hu : Weyl.Rational q u) (hq : 0 < q) (hm : m ≠ 0) (hb : q*m.natAbs ≤ B) :
    PositiveRational e (A.chart hg).symm B (fun t => A.ray i (u t/m)) := by
  refine ⟨q*m.natAbs,Nat.mul_pos hq (Int.natAbs_pos.mpr hm),hb,?_⟩
  intro t _ j
  dsimp only
  rw [A.second_first hc,A.first_ray]
  by_cases hji : j = i
  · rw [hji,Pi.single_eq_same]
    obtain ⟨n,hn⟩ := denom_of_cong (hu (m := 1) (x := t) rfl)
    obtain ⟨a,ha⟩ := signed_denom hm n
    refine ⟨a,?_⟩
    rw [Nat.cast_mul,← ha,← hn]
    ring
  rw [Pi.single_eq_of_ne hji]
  exact ⟨0,by simp⟩

theorem raw_unit (e : Coordinates K) (j : Fin dK) :
    ‖rawTime e (timeBasis e j)‖ ≤ ((1:ℕ):ℝ) := by
  rw [Nat.cast_one]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro a
  change ‖(e (e.symm (Pi.single j 1)) a:ℝ)‖ ≤ _
  rw [e.apply_symm_apply,Pi.single_apply]
  split <;> simp

theorem divided_smooth (hc : ∀ x y : X.G, Commute x y) (hg : X.ExactGrid)
    (hL : 0 < L) (i : X.I) (hu : Weyl.Regular e L B u) (hm : m ≠ 0) :
    ∀ t, PositiveBox e L t → ∀ j,
      (A.secondGauge hg).δ (A.ray i (u t/m)) (A.ray i (u (t+timeBasis e j)/m)) ≤ (B:ℝ)/L := by
  intro t ht j
  have hs := hu.step hL ht.raw (raw_unit e j) (q := 1) (by omega)
  rw [one_smul,Nat.cast_one,mul_one,mul_one] at hs
  refine (A.abelian_metric hc hg _ _).trans ?_
  rw [A.first_ray,A.first_ray,norm_sub_rev]
  have he (x y : ℝ) : (Pi.single i x : X.I → ℝ)-Pi.single i y = Pi.single i (x-y) := by
    funext j
    rw [Pi.sub_apply,Pi.single_apply,Pi.single_apply,Pi.single_apply]
    split <;> simp
  rw [he,← sub_div]
  exact (single_norm _ _).trans ((small_quotient hm _).trans hs)

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
