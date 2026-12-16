module

public import SarnakK.DetectKAbelianFactors

/-! # Uniform central factorization for commutative filtered groups -/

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



def abelianExponent (E r : ℕ) := 1+(8^r*E+8^r*E)

theorem abelianExponent_tower (E : ℕ) {u : ℕ → ℕ} (hu : TowerBound u) :
    TowerBound (fun n => abelianExponent E (u n)) := by
  have h := ((TowerBound.const 8).variable_pow hu).mul (TowerBound.const E)
  exact (TowerBound.const 1).add (h.add h)

theorem commuting_estimate (e : Coordinates K) (s : ℕ) :
    ∃ E : ℕ, ∀ r P L, 4 ≤ P → P^abelianExponent E r ≤ L →
      ∀ {X : PolynomialSpace e} {M : ℕ} (A : X.CentralData s M) (hg : X.ExactGrid),
        Fintype.card X.I ≤ r → (∀ x y : X.G, Commute x y) →
        ∀ g F m, AdaptedSignal A hg L P g F m → adaptedFactors A hg L (P^abelianExponent E r) g := by
  have hh := Weyl.family e
  unfold Weyl.Family at hh
  choose D hD using hh
  let E := (Finset.range (s+1)).sup D + 1
  refine ⟨E,?_⟩
  intro r P L hp hl X M A hg hr hc g F m h
  have hp' : 0 < P := by omega
  have hL := (pow_pos hp' _).trans_le hl
  obtain ⟨k,hj,hk,hs⟩ := abelian_row hc h hp hL hr
  obtain ⟨i,hi,hu⟩ := A.active hc h.polynomial hj
  have hd : D (X.degree i) ≤ E := by
    have ht : X.degree i ∈ Finset.range (s+1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (A.bound i))
    exact (Finset.le_sup (f := D) ht).trans (Nat.le_succ _)
  let B := budget P r ^ E
  have hb : budget P r ≤ B := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hbp : 0 < budget P r := hp'.trans_le (budget_ge _)
  have h₁ : budget P r ^ D (X.degree i) ≤ B := Nat.pow_le_pow_right hbp hd
  have h₂ : 2*(B*B) ≤ P^abelianExponent E r := by
    rw [abelianExponent,pow_add,pow_one,pow_add,pow_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₃ : B ≤ L :=
    (Nat.le_mul_of_pos_right _ (hbp.trans_le hb)).trans ((by omega : B*B ≤ 2*(B*B)).trans
      (h₂.trans hl))
  have ht := hD (X.degree i) (budget P r) L ((by omega : 2 ≤ P).trans (budget_ge _))
    (h₁.trans h₃) _ hu hs
  exact (A.commuting_factors hc h hL hj (fun j => (hk j).trans hb) hi hu (ht.mono h₁)).mono h₂

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
