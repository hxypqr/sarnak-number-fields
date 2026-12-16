module

public import SarnakK.CentredVolume
public import SarnakK.HeckeBridgeRealBounds

/-!
# Elementary upper bounds for the CRT modulus and model factors
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

open Hecke
variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K

theorem classModulus_le (w : ℕ) : classModulus w ≤ 2^(w*(w+1)) := by
  have hs : Fintype.card (Small w) ≤ w+1 := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)
  calc
    classModulus w ≤ ∏ _p : Small w, 2^w := by
      refine Finset.prod_le_prod fun p _ => ?_
      have hv := Finset.mem_range.mp (Finset.mem_filter.mp p.property).1
      exact (show p.val ≤ w by omega).trans Nat.lt_two_pow_self.le
    _ = 2^(w * Fintype.card (Small w)) := by rw [Finset.prod_const,Finset.card_univ,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs)

theorem modulus_tower {W : ℕ → ℕ} (h : TowerBound W) :
    TowerBound (fun n => classModulus (W n)) :=
  (h.mul (h.add (TowerBound.const 1))).exp.mono (fun n => classModulus_le (W n))

private theorem unit_weight_bound {R : Type} [CommRing R] [Fintype R] (x : R) :
    |(1-bad x) / (1-density R)| ≤ Fintype.card R := by
  have hn (y : R) : 0 ≤ 1 - bad y := by unfold bad; split <;> norm_num
  have hu : 1 ≤ (Fintype.card R:ℝ) * (1 - density R) := by
    have hp : (Fintype.card R:ℝ) ≠ 0 := by positivity
    have hs : 1 ≤ ∑ y : R, (1 - bad y) := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun y => 1 - bad y)
        (fun y _ => hn y) (Finset.mem_univ 1))
      simp [bad]
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hs
    rw [density,Fintype.expect_eq_sum_div_card,mul_sub,mul_one,mul_div_cancel₀ _ hp]
    exact hs
  have hpos := pos_of_mul_pos_right (zero_lt_one.trans_le hu) (Nat.cast_nonneg _)
  rw [abs_of_nonneg (div_nonneg (hn _) hpos.le),div_le_iff₀ hpos]
  exact (sub_le_self 1 (by unfold bad; split <;> norm_num : 0 ≤ bad x)).trans hu

local instance modelRing (p : Small w) : Fintype (ModRing K p.val) :=
  @Fintype.ofFinite _ (modRing_finite K (small_prime p).pos)

theorem factor_le (S : Finset (Finset (Fin m))) (a : Residues K w m) :
    |factor K S a| ≤ ((classModulus w:ℝ)^dK)^S.card := by
  rw [factor,Finset.abs_prod,classModulus,Nat.cast_prod,← Finset.prod_pow,← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
  intro p _
  rw [Finset.abs_prod,← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
  intro v _
  have h := unit_weight_bound (form v (a p))
  rw [card_modRing,Nat.cast_pow] at h
  exact h

theorem primeModel_le (w : ℕ) (x : 𝓞 K) :
    |primeModel K w x| ≤ |(dedekindZeta_residue K)⁻¹| * (classModulus w:ℝ)^dK := by
  let B : Finset (𝓞 K) := {x}
  let b : ↥B := ⟨x,Finset.mem_singleton_self _⟩
  let z : ↥B × (Fin 0 → ↥B) := (b,fun _ => b)
  let S : Finset (Finset (Fin 0)) := {∅}
  have he := model_on_cube K w B z S
  have h := factor_le S (residueOf K w B 0 z)
  simp only [S,Finset.card_singleton,pow_one,Finset.prod_singleton,cubeVertex,
    Finset.sum_empty,add_zero,z,b] at he h
  rw [he,abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

def scalarCost (K : Type) [Field K] [NumberField K] (w : ℕ) : ℝ :=
  1 + |(dedekindZeta_residue K)⁻¹| * (classModulus w:ℝ) ^ (Module.finrank ℚ K)

theorem scalarCost_one (K : Type) [Field K] [NumberField K] (w : ℕ) :
    1 ≤ scalarCost K w :=
  le_add_of_nonneg_right (by positivity)

theorem scalarCost_tower (K : Type) [Field K] [NumberField K]
    {W : ℕ → ℕ} (h : TowerBound W) : RealTowerBound (fun n => scalarCost K (W n)) := by
  have hq : RealTowerBound (fun n => (classModulus (W n):ℝ)) :=
    ⟨_,modulus_tower h,fun _ => le_rfl⟩
  exact (RealTowerBound.const 1).add ((RealTowerBound.const _).mul
    (hq.pow (fun _ => by positivity) _) (fun _ => by positivity))

end SarnakK.PrimeClasses
