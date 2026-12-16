module

public import SarnakK.TowerThreshold
public import SarnakK.TowerCutoffs

/-!
# Cell cardinality with moving precision and polynomial costs
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators


variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem BallSupply.cell_growth_rate (A : BallSupply K) {c C : ℕ → ℝ}
    (hc : ∀ m, 0 < c m) (hc' : RealTowerBound (fun m => (c m)⁻¹)) (hC : RealTowerBound C)
    (k : ℕ) : TowerEventually (fun m i => ∀ ξ P, A.Cell i ξ (c m) P →
      C m * ((i:ℝ)+1)^k ≤ (P.card:ℝ)) := by
  have hd : 0 < dK := Module.finrank_pos
  have hr : 1 < (2:ℝ)^dK := one_lt_pow₀ (by norm_num) hd.ne'
  have hp (m) : 0 < c m * (3/4) := mul_pos (hc m) (by norm_num)
  have hg := hC.div (hc'.inv_product (.const ((3:ℝ)/4)⁻¹) (fun _ => by norm_num))
    (fun m => (hp m).le)
  apply (TowerEventually.absorb hg (k+1) hr).mono
  intro m i hi ξ P h
  rw [div_mul_eq_mul_div,div_le_iff₀ (hp m),mul_comm _ (c m * (3/4)),pow_succ,
    ← mul_assoc] at hi
  exact le_of_mul_le_mul_right (hi.trans h.card_lower) (by positivity)

theorem BallSupply.cell_diagonal_rate (A : BallSupply K) {c ε G : ℕ → ℝ}
    (hc : ∀ m, 0 < c m) (hc' : RealTowerBound (fun m => (c m)⁻¹))
    (he : ∀ m, 0 < ε m) (he' : RealTowerBound (fun m => (ε m)⁻¹))
    (hg : ∀ m, 0 ≤ G m) (hg' : RealTowerBound G) :
    TowerEventually (fun m i => ∀ ξ P, A.Cell i ξ (c m) P →
      2*(G m)^2 ≤ ε m * (P.card:ℝ)) := by
  have h₁ := (RealTowerBound.const 2).mul (hg'.pow hg 2) (fun m => sq_nonneg _)
  apply (A.cell_growth_rate hc hc' (h₁.div he' (fun m => (he m).le)) 0).mono
  intro m i hi ξ P h
  have hh := hi ξ P h
  rwa [pow_zero,mul_one,div_le_iff₀ (he m),mul_comm (P.card:ℝ)] at hh

end SarnakK.Hecke
