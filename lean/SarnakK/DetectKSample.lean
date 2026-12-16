module

public import SarnakK.DetectKInverse

/-!
# Quantitative bounds on the commutator samples
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Hecke Lifting PowerPath
open scoped Classical BigOperators commutatorElement

def lawStep (s r b : ℕ) := lawExponent s r + b*s

def commPrice (s r : ℕ) :=
  lawStep s r (lawStep s r (lawStep s r (lawExponent s r * sampleRange s)))

theorem commPrice_tower {s : ℕ} {u : ℕ → ℕ} (hu : TowerBound u) :
    TowerBound (fun n => commPrice s (u n)) := by
  have h : TowerBound (fun n => lawExponent s (u n)) :=
    (((TowerBound.const s).mul (hu.add hu)).add (TowerBound.const 2)).add (TowerBound.const s)
  have ha (v : ℕ → ℕ) (hv : TowerBound v) :
      TowerBound (fun n => lawStep s (u n) (v n)) := h.add (hv.mul (TowerBound.const s))
  exact ha _ (ha _ (ha _ (h.mul (TowerBound.const _))))

namespace CentralData

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M r b : ℕ} (A : X.CentralData s M)

include A in
theorem law_growth (hr : Fintype.card X.I ≤ r) (hm : 2 ≤ M) {x y : X.G}
    (hx : ‖X.coord x‖ ≤ (M:ℝ)^b) (hy : ‖X.coord y‖ ≤ (M:ℝ)^b) :
    ‖X.coord (x*y)‖ ≤ (M:ℝ)^lawStep s r b ∧
    ‖X.coord (x⁻¹)‖ ≤ (M:ℝ)^lawStep s r b := by
  have hM : 1 ≤ (M:ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hR := one_le_pow₀ hM (n := b)
  have h : (lawCost r s M:ℝ) * ((M:ℝ)^b)^s ≤ (M:ℝ)^lawStep s r b := by
    rw [lawStep,pow_add,pow_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast law_cost_le_power hm) (by positivity)
  exact ⟨(A.law.product hr hR hx hy).trans h,(A.law.inverse hr hR hx).trans h⟩

include A in
theorem sample_power (hr : Fintype.card X.I ≤ r) (hm : 2 ≤ M)
    (i : X.I) {n : ℕ} (hn : n ≤ s+1) :
    ‖X.coord ((X.generator i)^n)‖ ≤ (M:ℝ)^(lawExponent s r * sampleRange s) := by
  have hM : 1 ≤ (M:ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  rw [pow_mul]
  exact (A.gen_growth hr hm i n).trans (pow_le_pow_right₀ (one_le_pow₀ hM)
    (Finset.le_sup (f := growth s) (Finset.mem_range.mpr (show n < s+2 by omega))))

include A in
theorem comm_growth (hr : Fintype.card X.I ≤ r) (hm : 2 ≤ M)
    (i j : X.I) {n m : ℕ} (hn : n ≤ s+1) (hm' : m ≤ s+1) :
    ‖X.coord ⁅(X.generator i)^n,(X.generator j)^m⁆‖ ≤ (M:ℝ)^commPrice s r := by
  have hM : 1 ≤ (M:ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hs : 1 ≤ s := (A.positive i).trans_le (A.bound _)
  have hx := A.sample_power hr hm i hn
  have hy := A.sample_power hr hm j hm'
  obtain ⟨hxy,hi⟩ := A.law_growth hr hm hx hy
  have hj := (A.law_growth hr hm hy hx).2
  have hh := (A.law_growth hr hm hi hj).1
  have hd (k : ℕ) : k ≤ lawStep s r k :=
    (Nat.le_mul_of_pos_right k hs).trans (Nat.le_add_left _ _)
  rw [commutatorElement_def,mul_assoc _ _ ((X.generator j)^m)⁻¹]
  exact (A.law_growth hr hm (hxy.trans (pow_le_pow_right₀ hM (hd _))) hh).1

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
