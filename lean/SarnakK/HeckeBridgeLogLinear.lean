module

public import SarnakK.HeckeBridgeLogInverse
public import SarnakK.HeckeBridgeLinearPlanes
public import SarnakK.HeckeBridgeFirstCoefficient

/-!
# Subgroup embeddings act linearly in logarithmic coordinates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

namespace Bundle.Flag
open Interpolation Malcev Hecke OrdinaryLaw
variable {e : Coordinates K} {d k s u v n h i L D Q M : ℕ} {P : Finset (𝓞 K)}
    [PseudoMetricSpace G] {S : Bundle K G B} {F : Flag e S d k s}
    {g γ E R : 𝓞 K → G}
local notation "dK" => Module.finrank ℚ K
local notation "X₀" => F.space.coord

open PowerGrid MvPolynomial
variable {b j l : ℕ} {x y z a : G}

open Transport

theorem Arithmetic.log_coeff (h : F.Arithmetic) (x : G) (i : F.I) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ s ∧
      (∀ n : ℕ, F.principal (x^n) i = p.eval (n:ℝ)) ∧
      p.coeff 0 = 0 ∧ p.coeff 1 = F.principalLog x i := by
  obtain ⟨p,hp,he⟩ := (h.powers x (.inl i)).mono (F.base_bound i)
  refine ⟨p,hp,he,?_,(blend_coeff hp he 1).symm⟩
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simpa only [Nat.cast_zero,pow_zero,h.law.zero,Pi.zero_apply] using (he 0).symm

namespace SubgroupModel
variable (Y : SubgroupModel F b)

theorem projectedFormula (i : F.I) :
    ∃ p : MvPolynomial Y.V.I ℚ, PolySize s b p ∧
      ∀ x, F.principal (Y.ι x) i = p.eval₂ (algebraMap ℚ ℝ) (Y.V.principal x) := by
  obtain ⟨p,hp,he⟩ := Y.graded_ι (.inl i)
  let u : Y.V.I → Y.V.space.I := Sum.inl
  have hu : Function.Injective u := Sum.inl_injective
  refine ⟨_,hp.project hu,?_⟩
  intro x
  have h₀ : F.principal (Y.ι (Y.V.sectionAt x)) = F.principal (Y.ι x) := by
    apply (F.projection _ _).mp
    rw [Y.inc.projection,Y.inc.projection,Y.V.sectionAt_projection]
  rw [← h₀]
  change F.space.coord (Y.ι _) (.inl i) = _
  rw [he]
  symm
  apply eval_project
  · intro j
    change (Y.V.coord (Y.V.sectionAt x)).1 j = _
    rw [Y.V.sectionAt_coord]
    rfl
  rintro (j|j) hj
  · exact (hj ⟨j,rfl⟩).elim
  change (Y.V.coord (Y.V.sectionAt x)).2 j = 0
  rw [Y.V.sectionAt_coord]
  rfl

theorem linear_image (ha : F.Arithmetic) :
    ∃ A : Matrix F.I Y.V.I ℚ,
      (∀ i j, (A i j).num.natAbs ≤ b) ∧ (∀ i j, (A i j).den ≤ b) ∧
      ∀ x, F.principalLog (Y.ι x) = evaluateMatrix A (Y.V.principalLog x) := by
  choose p hp he using Y.projectedFormula
  let A : Matrix F.I Y.V.I ℚ := fun i j => (p i).coeff (Finsupp.single j 1)
  refine ⟨A,fun i _ => (hp i).num _,fun i _ => (hp i).den _,?_⟩
  intro x
  choose v hv hv' h₀ h₁ using Y.arithmetic.log_coeff x
  funext i
  obtain ⟨P,_,hP,_,hP'⟩ := ha.log_coeff (Y.ι x) i
  obtain ⟨Q,hQ,_,hQ'⟩ := first_coefficient (p i) v h₀
  have h : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨n,rfl⟩
    change P.eval (n:ℝ) = Q.eval (n:ℝ)
    rw [← hP,← map_pow,he,hQ]
    exact congrArg (fun y => (p i).eval₂ (algebraMap ℚ ℝ) y) (funext fun j => hv' j n)
  rw [← hP',h,hQ',evaluateMatrix]
  exact Finset.sum_congr rfl fun j _ => congrArg (fun t => (A i j:ℝ)*t) (h₁ j)

end SubgroupModel
end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
