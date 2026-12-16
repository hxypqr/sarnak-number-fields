module

public import SarnakK.HeckeBridgePowerStep
public import SarnakK.MarkWaveRecoverLaws
public import SarnakK.MarkWaveTopWeight

/-!
# The first coefficient of integer powers in a rational flag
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

def logarithm (U : Flag e S d k s) (x : G) (i : U.space.I) :=
  blend s 1 (fun n => U.space.coord (x^n) i)

structure LogChart (U : Flag e S d k s) (b : ℕ) where
  X : G ≃ (U.space.I → ℝ)
  zero : X 1 = 0
  forward : ∀ i, ∃ p, PolySize s b p ∧ weightedTotalDegree U.space.degree p ≤ U.space.degree i ∧
    ∀ x, X x i = p.eval₂ (algebraMap ℚ ℝ) (U.space.coord x)
  backward : ∀ i, ∃ p, PolySize s b p ∧ weightedTotalDegree U.space.degree p ≤ U.space.degree i ∧
    ∀ x, U.space.coord x i = p.eval₂ (algebraMap ℚ ℝ) (X x)
  base : ∀ x y, (∀ i : U.I, X x (.inl i) = X y (.inl i)) → S.φ x = S.φ y
  sectionPoly : ∀ i : U.I, ∃ p, PolySize s b p ∧
    ∀ x, X x (.inl i) = p.eval₂ (algebraMap ℚ ℝ) (U.coord x).1
  X_eq : ∀ x i, X x i = blend s 1 (fun n => U.space.coord (x^n) i)

theorem degree_le (F : Flag e S d k s) (a : F.space.I) : F.space.degree a ≤ s := by
  rcases a with i|i
  · exact F.base_bound i
  exact F.bound i

theorem Arithmetic.powers (ha : F.Arithmetic) (x : G) (i : F.space.I) :
    HasDegree (F.space.degree i) (fun n => X₀ (x^n) i) := by
  apply polynomial_powers ha.degree_pos ha.law.zero
  intro j
  obtain ⟨p,_,hp,he⟩ := (ha.graded_formula j).2
  exact ⟨p,hp,he⟩

theorem logarithm_zero (ha : F.Arithmetic) : F.logarithm 1 = 0 := by
  funext i
  simp [logarithm,blend,ha.law.zero]

theorem Arithmetic.logarithm_degree (_ha : F.Arithmetic)
    {g : 𝓞 K → G} (hg : g ∈ S.paths) (a : F.space.I) :
    (Terms.monomials e (F.space.degree a)).Spans (fun t => F.logarithm (g t) a) := by
  unfold logarithm blend
  apply Terms.Spans.sums
  intro j _
  have h := (F.space.graded _).mp (S.paths.pow_mem hg (j+1)) a
  simpa only [Pi.pow_apply,mul_comm ((Interpolation.gridWeight s 1 j):ℝ)] using
    h.scalar ((Interpolation.gridWeight s 1 j):ℝ)

end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
