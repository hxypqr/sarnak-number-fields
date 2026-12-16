module

public import SarnakK.RowBridgeFamily
public import SarnakK.LawEntropyPrimeSlots

/-!
# A single nominal product controls every actual tuple in a dyadic grid
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

open Hecke PrimeTransfer EntropyGrid
variable {K S : Type} [Field K] [NumberField K] {e : Coordinates K}
    {A : BallSupply K} {C L : ℕ} {P : Source A} {W : Mesh K C L}
    (G : RowGeometry e)

theorem cell_compare (B : EntropyGrid.Range P W) (j : B.Cell) (p : B.Labels j) :
    MultiplierControl e (B.generator j p) (B.nominal j) (1 + G.C/L) := by
  have hL : 0 < L := (by decide : 0 < 2).trans_le B.fine
  exact G.compare (by positivity : 0 < (2:ℕ)^j.1.val) (by positivity)
    (mt Ideal.span_singleton_eq_bot.mpr (B.prime j p).ne_zero)
    (A.scaled _ _ (B.member j p)) (B.arch j p (B.least j).choose)

variable [Fintype S] (B : S → EntropyGrid.Range P W) (b : (slots B).Tuple)

theorem slots_norm_product (hp : Pairwise (fun i j => IsCoprime
      ((slots B).ideals i) ((slots B).ideals j))) (d : ∀ s, (B s).Labels (b s)) :
    (Ideal.absNorm (rowModulus (chosenIdeals (slots B).ideals b) d) : ℝ) =
      ∏ s, EntropyGrid.norm ((B s).generator (b s) (d s)) := by
  rw [rowModulus_product _ (chosenIdeals_coprime _ hp b),map_prod,Nat.cast_prod]
  rfl

set_option maxHeartbeats 2200000 in
def gridRows {θ : ℝ}
    (hp : Pairwise (fun i j => IsCoprime ((slots B).ideals i) ((slots B).ideals j)))
    (hθ : (1 + G.C/L)^Fintype.card S ≤ θ) :
    RowFamily e (chosenIdeals (slots B).ideals b) ((slots B).spanSize b) θ where
  centre := ∏ s, (B s).nominal (b s)
  nonzero := Finset.prod_ne_zero_iff.mpr fun s _ => mt Ideal.span_singleton_eq_bot.mpr
    ((B s).prime (b s) ((B s).least (b s)).choose).ne_zero
  norm := by
    rw [← Ideal.prod_span_singleton,map_prod,Nat.cast_prod]
    rfl
  entry d := ∏ s, (B s).generator (b s) (d s)
  ne d := Finset.prod_ne_zero_iff.mpr fun s _ =>
    mt Ideal.span_singleton_eq_bot.mpr ((B s).prime (b s) (d s)).ne_zero
  generated d := by
    rw [rowModulus_product _ (chosenIdeals_coprime _ hp b),← Ideal.prod_span_singleton]
  nearby d := by
    have hc : 0 ≤ G.C := (by norm_num : (0:ℝ) ≤ 2).trans G.large
    have h := MultiplierControl.prod
      (fun s => cell_compare G (B s) (b s) (d s)) (fun s => by positivity)
    rw [Finset.prod_const,Finset.card_univ] at h
    exact fun x => (h x).trans (mul_le_mul_of_nonneg_right hθ (norm_nonneg _))
  lower d := by
    rw [slots_norm_product B b hp d]
    exact Finset.prod_le_prod₀ (fun s _ => ((B s).x_pos _).le) (fun s _ => (B s).x_lower _ _)
  upper d := by
    rw [slots_norm_product B b hp d]
    calc
      _ ≤ ∏ s, (1 + G.C/L) * (B s).x (b s) := by
        refine Finset.prod_le_prod₀ (fun s _ => Nat.cast_nonneg _) fun s _ => ?_
        refine ((B s).x_close _ _).trans ?_
        have := (B s).x_pos (b s)
        exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
          (div_le_div_of_nonneg_right G.large (by positivity))) this.le
      _ ≤ _ := by
        rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
        exact mul_le_mul_of_nonneg_right hθ ((slots B).spanSize_pos b).le

end SarnakK.OrdinaryLaw
