module

public import SarnakK.RowSignPowerRate
public import SarnakK.RowSignControlled

/-!
# Choosing the CRT modulus and scale for the short patterns
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

open Hecke PrimeTransfer.MarkWave
variable {K : Type} [Field K] [NumberField K]

private theorem half_budget {a b : ℝ} {m N : ℕ} (hb : 0 < b) (hN : 0 < N)
    (h : 2*a * (b⁻¹)^m ≤ N) : a / N ≤ b^m / 2 := by
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at h
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [h]

theorem QuantitativeKai.controlled {e : Coordinates K} (h : QuantitativeKai e) :
    ControlledModel e := by
  intro m hm C hC δ hδ hd
  obtain ⟨A,B,hA,hB,I,W,hpower⟩ := h.power_rate m hm
  let p := (2:ℕ)^m
  have hp : RealTowerBound (fun n => ((δ n)⁻¹)^p) :=
    hδ.pow (fun n => (inv_pos.mpr (hd n)).le) p
  have hp' (n : ℕ) : 0 ≤ ((δ n)⁻¹)^p := by have := hd n; positivity
  obtain ⟨g,hg,hg'⟩ := (RealTowerBound.const (2*B)).mul hp hp'
  let w (n : ℕ) := g n + (W+1)
  have hw : TowerBound w := hg.add (TowerBound.const _)
  have hcost := classCost_tower K m hw
  have hmul := (RealTowerBound.const 2).mul
    ((RealTowerBound.const A).mul hcost (fun n => (classCost_pos K m (w n)).le))
    (fun n => mul_nonneg hA.le (classCost_pos K m (w n)).le)
  obtain ⟨f,hf,hf'⟩ := hmul.mul hp hp'
  let T (n : ℕ) := f n + classModulus (w n) + I
  have hT : TowerBound T := (hf.add (modulus_tower hw)).add (TowerBound.const _)
  refine ⟨w,T,fun n => scalarCost K (w n),hw,hT,scalarCost_tower K hw,
    fun n => zero_lt_one.trans_le (scalarCost_one _ _),fun n x =>
      (primeModel_le (w n) x).trans (le_add_of_nonneg_left zero_le_one),?_⟩
  intro n i hi
  have hi₁ : f n + classModulus (w n) + I ≤ i := hi
  have hq : classModulus (w n) ≤ i := by omega
  have hI : I ≤ i := by omega
  have hw' : W ≤ w n := by unfold w; omega
  have hi' := (classModulus_pos (w n)).trans_le hq
  have hR : (2:ℝ)^i ≤ C*((2^i:ℕ):ℝ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact le_mul_of_one_le_left (by positivity) hC
  have ha : (A * classCost K m (w n)) / i ≤ δ n ^ p / 2 := by
    apply half_budget (hd n) hi'
    exact (hf' n).trans (Nat.cast_le.mpr (by omega))
  have hb : B / w n ≤ δ n ^ p / 2 := by
    apply half_budget (hd n) (by unfold w; omega)
    exact (hg' n).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have hl := (hpower i (w n) hI hw' hq _ hR).trans (add_le_add ha hb)
  rw [add_halves] at hl
  by_contra! hc
  exact (pow_lt_pow_left₀ hc (hd n).le (by positivity : (2:ℕ)^m ≠ 0)).not_ge hl

theorem QuantitativeKai.patterns {e : Coordinates K} (h : QuantitativeKai e) :
    ShortPatterns e :=
  h.controlled.patterns

end SarnakK.PrimeClasses
