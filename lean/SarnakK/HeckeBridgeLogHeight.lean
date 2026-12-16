module

public import SarnakK.HeckeBridgePolynomialFormula
public import SarnakK.HeckeBridgeLogInverse

/-!
# Uniform polynomial heights for taking the logarithm in a flag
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

def termPrice (s k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => termPrice s k n + combine (termPrice s k n + s + (k+k) + 1)

theorem termPrice_tower {k : ℕ → ℕ} (s n : ℕ) (hk : TowerBound k) :
    TowerBound (fun m => termPrice s (k m) n) := by
  induction n with
  | zero => exact TowerBound.const _
  | succ n ih =>
    exact ih.add (combine_tower (((ih.add (TowerBound.const s)).add (hk.add hk)).add
      (TowerBound.const 1)))

theorem termPrice_mono (s k : ℕ) : Monotone (termPrice s k) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

theorem Arithmetic.powerFormula (h : F.Arithmetic) (a : F.space.I) (n : ℕ) :
    Represented X₀ (termPrice s k n) (fun x => X₀ (x^n) a) := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero,h.law.zero,Pi.zero_apply]
    exact Represented.zero X₀
  | succ n ih =>
    obtain ⟨p,hp,he⟩ := (h.law.formula a).2
    let B := termPrice s k n + s + (k+k) + 1
    have hc : Fintype.card (F.space.I ⊕ F.space.I) ≤ B := by
      rw [Fintype.card_sum]; unfold B; have := F.card; omega
    rw [termPrice]
    apply Represented.mono (b := combine B) _ (Nat.le_add_left _ _)
    refine Represented.plug (hp.mono (show s ≤ B by unfold B; omega) (by unfold B; omega))
      (F.card.trans (by unfold B; omega)) hc
      (v := fun x => Sum.elim (X₀ (x^n)) (X₀ x)) ?_ ?_
    · rintro (i|i)
      · exact (ih i).mono (by unfold B; omega)
      exact (Represented.coord X₀ i).mono (by unfold B; omega)
    intro x
    rw [pow_succ,he]

def linearBlend (s : ℕ) : MvPolynomial (Fin (s+1)) ℚ :=
  ∑ i : Fin (s+1), MvPolynomial.X i * MvPolynomial.C (Interpolation.gridWeight s 1 i)

def blendPrice (s : ℕ) := (PolySize.bound (linearBlend s)).choose

def logPrice (s k : ℕ) := combine (blendPrice s + k + (s+1) + termPrice s k (s+1))

theorem logPrice_tower {k : ℕ → ℕ} (s : ℕ) (hk : TowerBound k) :
    TowerBound (fun m => logPrice s (k m)) :=
  combine_tower ((((TowerBound.const _).add hk).add (TowerBound.const _)).add
    (termPrice_tower s (s+1) hk))

theorem Arithmetic.logFormula (h : F.Arithmetic) (a : F.space.I) :
    Represented X₀ (logPrice s k) (fun x => F.logarithm x a) := by
  let B := blendPrice s + k + (s+1) + termPrice s k (s+1)
  have hb : PolySize (blendPrice s) (blendPrice s) (linearBlend s) :=
    (PolySize.bound _).choose_spec
  refine Represented.plug (hb.mono (show blendPrice s ≤ B by unfold B; omega)
    (show blendPrice s ≤ B by unfold B; omega)) (F.card.trans (by omega))
    (by rw [Fintype.card_fin]; omega)
    (v := fun x (j : Fin (s+1)) => X₀ (x^(j.val+1)) a) ?_ ?_
  · intro j
    exact (h.powerFormula _ _).mono ((termPrice_mono _ _ j.isLt).trans (Nat.le_add_left _ _))
  intro x
  simp only [linearBlend,MvPolynomial.eval₂_sum,MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_X,MvPolynomial.eval₂_C]
  exact (Fin.sum_univ_eq_sum_range (fun i =>
    X₀ (x^(i+1)) a * (Interpolation.gridWeight s 1 i:ℝ)) (s+1)).symm

theorem Arithmetic.forward (h : F.Arithmetic) (a : F.space.I) :
    ∃ p, PolySize s (logPrice s k) p ∧ weightedTotalDegree F.space.degree p ≤ F.space.degree a ∧
      ∀ x, F.logarithm x a = p.eval₂ (algebraMap ℚ ℝ) (X₀ x) := by
  obtain ⟨p,hp,he⟩ := h.logFormula a
  have hw : weightedTotalDegree F.space.degree p ≤ F.space.degree a := by
    apply F.space.recover
    intro g hg
    simp only [← he]
    exact h.logarithm_degree hg _
  exact ⟨p,Represented.graded h.degree_pos hp (hw.trans (F.degree_le a)),hw,he⟩

end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
