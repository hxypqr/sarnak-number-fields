module

public import SarnakK.DetectKQuotient

/-!
# From metric central factorization to graph detection

All constants in the metric comparison have a fixed power cost
in the height. The input still refers to polynomial charts. The
passage to adapted Mal'cev coordinates remains separate.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Hecke Lifting Interpolation PolynomialSpace
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K} {s r M : ℕ}

def MetricCentralEstimate (e : Coordinates K) (s : ℕ) : Prop :=
  ∃ D : ℕ → ℕ, (∀ u : ℕ → ℕ, TowerBound u → TowerBound (fun n => D (u n))) ∧
    (∀ r, 0 < D r) ∧ ∀ r M L, 11 ≤ M → M^(D r) ≤ L →
    ∀ {X : PolynomialSpace e} (A : X.CentralData s M), X.ExactGrid → Fintype.card X.I ≤ r →
    ∀ g F m, QuotientSignal A L g F m → metricFactors A L (M^(D r)) g

def lawExponent (s r : ℕ) := s*(r+r) + 2 + s

def metricExponent (s r : ℕ) := lawExponent s r * (s+2)

theorem metricExponent_tower {u : ℕ → ℕ} (hu : TowerBound u) :
    TowerBound (fun n => metricExponent s (u n)) :=
  ((((TowerBound.const s).mul (hu.add hu)).add (TowerBound.const 2)).add (TowerBound.const s)).mul
    (TowerBound.const (s+2))

theorem law_cost_le_power (hM : 2 ≤ M) : lawCost r s M ≤ M^lawExponent s r := by
  have hs : s+1 ≤ M^s := (Nat.lt_two_pow_self (n := s)).trans_le
    (Nat.pow_le_pow_left hM s)
  have hm : M+1 ≤ M^2 := by nlinarith
  rw [lawExponent,pow_add,pow_add,pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hs _) hm) hs

theorem metric_cost_le_power (hM : 2 ≤ M) : conjugateCost r s M ≤ M^metricExponent s r := by
  have h := law_cost_le_power (s := s) (r := r) hM
  rw [metricExponent,pow_mul,pow_succ,pow_succ']
  exact Nat.mul_le_mul (Nat.mul_le_mul h (Nat.pow_le_pow_left h _)) h

theorem MetricCentralEstimate.integral (h : MetricCentralEstimate e s) :
    IntegralCentralEstimate e s := by
  obtain ⟨D,hD,_,h⟩ := h
  refine ⟨fun r => metricExponent s r + D r + 1, fun u hu =>
    ((metricExponent_tower hu).add (hD u hu)).add (TowerBound.const 1),fun _ => Nat.succ_pos _,?_⟩
  intro r M L hm hl X A hX hr g ψ m he
  have hM : 2 ≤ M := by omega
  have hc : conjugateCost r s M * M^D r < M^(metricExponent s r + D r + 1) := by
    rw [pow_succ,pow_add]
    refine (Nat.mul_le_mul_right _ (metric_cost_le_power hM)).trans_lt ?_
    have hp : 0 < M := by omega
    exact lt_mul_of_one_lt_right (by positivity) hM
  have hL := hc.trans_le hl
  obtain ⟨F,hF⟩ := he.quotient
  have ha := (Nat.le_mul_of_pos_left _ (conjugateCost_pos r s M)).trans hL.le
  exact (h r M L hm ha A hX hr g F m hF).coordinates hr hL hc.le

theorem MetricCentralEstimate.graphs (h : MetricCentralEstimate e s) :
    Lifting.Bundle.Flag.GraphDetection e s :=
  h.integral.graphs

end SarnakK.PrimeTransfer.MarkWave
