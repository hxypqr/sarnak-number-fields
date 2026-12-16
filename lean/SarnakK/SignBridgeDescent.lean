module

public import SarnakK.SignBridgeHilbert
public import SarnakK.WeightedDescent

/-!
# Uniform finite descent for aligned rows

A row is an entire box of signs at a single start. The phase and the
test may both depend on this start. One common choice of the two bands
is used for all the steps and all these choices.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent
open scoped BigOperators

variable {I J : Type} [Fintype I] [Fintype J]

def BandSteps (w f : I × J → ℝ) (S : Set (J → ℂ)) (δ : ℝ) (m : ℕ) (ε : ℝ) : Prop :=
  ∃ (β : Type) (_ : Fintype β),
    let E := EuclideanSpace ℝ β
    ∃ (L : EuclideanSpace ℝ (I × J) →ₗᵢ[ℝ] E) (D : E →+ E) (U V N : E → E)
      (Test : ℕ → E → Prop),
    let X := L (weightMap w (unitVector f))
    (∀ t, D (L t) = L (weightMap w t)) ∧
    (∀ (a : I → ℂ) (φ : I → J → ℂ), (∀ i, ‖a i‖ ≤ 1) → (∀ i, φ i ∈ S) →
      Test 0 (L (rowVector a φ))) ∧
    ∀ n < m, ∀ A, Test n A → δ / 2 ≤ score X D A →
      Nonempty (Upper X D U V N A (Test (n+1)) ε)

theorem row_descent_parameters {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 < δ) :
    ∃ m : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
        (w f : I × J → ℝ) (S : Set (J → ℂ)),
        (∀ u, 0 ≤ w u) → (∀ u, |f u| ≤ 1) → (∀ i, (𝔼 j, w (i,j)) ≤ M) →
        (∀ φ ∈ S, ∀ j, ‖φ j‖ ≤ 1) → BandSteps w f S δ m ε →
        ∀ φ : I → J → ℂ, (∀ i, φ i ∈ S) →
          (𝔼 i, ‖𝔼 j, (w (i,j) : ℂ) * ((f (i,j) : ℂ) * φ i j)‖) ≤ δ := by
  have hpos := zero_lt_one.trans_le hM
  have hg : 0 < decrement δ M := by unfold decrement; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (M / decrement δ M)
  let ε := min (δ / (8 * ((m : ℝ) + 1))) (decrement δ M / 8)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hbudget := (le_div_iff₀ (by positivity : 0 < 8 * ((m : ℝ) + 1))).mp
    (show ε ≤ δ / (8 * ((m : ℝ) + 1)) from min_le_left _ _)
  have he : 8 * ε ≤ decrement δ M := by
    linarith only [show ε ≤ decrement δ M / 8 from min_le_right _ _]
  have he' : ε ≤ δ / 4 := by
    linarith only [hbudget,hε,mul_nonneg (Nat.cast_nonneg m) hε.le]
  have hcost : 8 * (m : ℝ) * ε ≤ δ := by linarith only [hbudget,hε]
  refine ⟨m,ε,hε,?_⟩
  intro I J _ _ _ _ w f S hw hf hmean hS hs φ hφ
  obtain ⟨a,ha,heq⟩ := rowVector_select w f hw φ
  have hx : ‖weightMap w (unitVector f)‖ ^ 2 ≤ M := by
    refine (unitVector_energy_le f w hf hw).trans ?_
    rw [average_rows]
    exact (Finset.expect_le_expect fun i _ => hmean i).trans_eq (Fintype.expect_const _)
  have hy := (rowVector_bounded ha (fun i => hS _ (hφ i))).trans hM
  obtain ⟨β,fin,L,D,U,V,N,Test,hD,hbase,hstep⟩ := hs
  have hx' : ‖L (weightMap w (unitVector f))‖ ^ 2 ≤ M := by rw [L.norm_map]; exact hx
  have hy' : ‖L (rowVector a φ)‖ ^ 2 ≤ M := by rw [L.norm_map]; exact hy
  have hb := finite_bound hpos hx' hδ hε ((div_lt_iff₀ hg).mp hm) he' he hcost hy'
    (hbase a φ ha hφ) hstep
  unfold score at hb
  rw [hD,L.inner_map_map,heq] at hb
  exact hb.le.trans (by linarith)

end SarnakK.WeightedDescent
