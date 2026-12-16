module

public import SarnakK.DetectKFactors

/-!
# Central detection from a factorization in adapted coordinates

The first-kind coordinates use the logarithms of the integral
generators. The second-kind coordinates use the ordered product of
their one-parameter subgroups. The hypothesis below uses only those
two charts in the signal and in the conclusion.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Hecke Lifting PolynomialSpace
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K} {s : ℕ}

def AdaptedCentralEstimate (e : Coordinates K) (s : ℕ) : Prop :=
  ∃ D : ℕ → ℕ, (∀ u : ℕ → ℕ, TowerBound u → TowerBound (fun n => D (u n))) ∧
    (∀ r, 0 < D r) ∧ ∀ r M P L, 11 ≤ M → M ≤ P → P^(D r) ≤ L →
    ∀ {X : PolynomialSpace e} (A : X.CentralData s M) (hg : X.ExactGrid),
    Fintype.card X.I ≤ r → FilteredGroup A →
    (∀ d x, x ∈ A.layer d ↔ starts X.degree d (A.firstKind x)) →
    (∀ v, A.chart hg v ∈ X.lattice ↔ ∀ i, ∃ n : ℤ, v i = n) →
    ∀ g F m, AdaptedSignal A hg L P g F m → adaptedFactors A hg L (P^(D r)) g

theorem AdaptedCentralEstimate.intrinsic (h : AdaptedCentralEstimate e s) :
    IntrinsicCentralEstimate e s := by
  obtain ⟨D,hD,hd,h⟩ := h
  let b (r : ℕ) := (1+chartPrice s r)*D r
  have hb (r : ℕ) : 0 < b r := Nat.mul_pos (by omega) (hd _)
  refine ⟨fun r => factorPrice s r (b r),
    fun u hu => factorPrice_tower hu (((TowerBound.const 1).add (chartPrice_tower hu)).mul
      (hD u hu)),fun r => (hb r).trans_le factorPrice_self,?_⟩
  intro r M N L hm hn hl X A hg hr hf g F m he
  let P := N^(1+chartPrice s r)
  have hp : N * M^chartPrice s r ≤ P := by
    unfold P
    rw [pow_add,pow_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
  have hM : 0 < M := by omega
  have hP : M ≤ P := hn.trans ((Nat.le_mul_of_pos_right _ (pow_pos hM _)).trans hp)
  have hL : P^D r ≤ L := by
    unfold P
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) factorPrice_self).trans hl
  have ha := h r M P L hm hP hL A hg hr hf A.adapted (A.chart_grid hg) g F m
    (he.adapted hg hr (by omega) hn hp)
  unfold P at ha
  rw [← pow_mul] at ha
  exact ha.intrinsic hr (by omega) hn

theorem AdaptedCentralEstimate.graphs (h : AdaptedCentralEstimate e s) :
    Lifting.Bundle.Flag.GraphDetection e s :=
  h.intrinsic.graphs

end SarnakK.PrimeTransfer.MarkWave
