module

public import SarnakK.LawEntropyPacket
public import SarnakK.RowBridgeChebyshev

/-!
# Charging fresh residue labels to the new volume
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] (S : EntropySlots K) (b : S.Tuple)

def residueFactor (K : Type) [Field K] [NumberField K] : ℝ :=
  1 + 2 * Module.finrank ℚ K * Real.log 4

theorem residueFactor_pos : 0 < residueFactor K := by
  unfold residueFactor
  have h := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  positivity

omit [NumberField K] in
theorem EntropySlots.slot_le_span (hx : ∀ s, 1 ≤ S.x s (b s)) (s : S.S) :
    S.x s (b s) ≤ S.spanSize b := by
  unfold EntropySlots.spanSize
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
  exact le_mul_of_one_le_right (S.norm_pos _ _).le (Finset.one_le_prod₀ fun t _ => hx t)

/-- Charging residue data only once per distinct prime ideal saves a
logarithm compared with multiplying the number of labels by their
maximum bit length. -/
theorem EntropySlots.publicCost_bound
    (hp : Pairwise (fun i j => IsCoprime (S.ideals i) (S.ideals j)))
    (hprime : ∀ i, (S.ideals i).IsPrime) (hx : ∀ s, 1 ≤ S.x s (b s))
    {q : Ideal (𝓞 K)} (hq : 1 + Real.log (2 * (Ideal.absNorm q : ℝ)) ≤ S.spanSize b) :
    1 + S.publicCost q b ≤ residueFactor K * S.spanSize b := by
  have hhi (i) : (Ideal.absNorm (chosenIdeals S.ideals b i) : ℝ) ≤ 2 * S.spanSize b := by
    exact (S.norm_upper i.1 (b i.1) i.2).trans
      (mul_le_mul_of_nonneg_left (S.slot_le_span b hx i.1) (by norm_num))
  have hpos (i) : 0 < Ideal.absNorm (chosenIdeals S.ideals b i) := by
    exact Nat.cast_pos.mp ((S.norm_pos i.1 (b i.1)).trans_le (S.norm_lower i.1 (b i.1) i.2))
  have h := prime_log_budget (chosenIdeals S.ideals b) (fun i => hprime (chooseLabel b i))
    (chosenIdeals_coprime S.ideals hp b) (mul_nonneg (by norm_num) (S.spanSize_pos b).le)
    hpos hhi
  unfold EntropySlots.publicCost EntropySlots.logResidues residueFactor
  linarith only [hq,h]

variable {M g D T H V X C z : ℝ}

set_option maxHeartbeats 700000 in
theorem residue_growth (hm : 0 ≤ M) (hD : 1 ≤ D) (ht : 1 ≤ T)
    (hc : 0 ≤ C) (hx : 0 ≤ X)
    (hprice : 8 * D * T ≤ Real.exp (g / 10))
    (hrate : C * M * Real.exp (3*g/2) ≤ H)
    (hsize : H * X ≤ D * V) (hz : z ≤ C * X) :
    M * T^2 * z ≤ V * Real.exp (-nextRate g) / 2 := by
  have h₁ : 2 * D * T^2 ≤ Real.exp (g/5) := by
    have h₂ : 2 * D ≤ 64 * D^2 := by nlinarith
    calc
      _ ≤ 64 * D^2 * T^2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
      _ = (8 * D * T)^2 := by ring
      _ ≤ Real.exp (g/10)^2 := pow_le_pow_left₀ (by positivity) hprice _
      _ = _ := by rw [sq,← Real.exp_add]; congr 1; ring
  have hd : 0 < D := by positivity
  have he : 0 < Real.exp (nextRate g) := Real.exp_pos _
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (by norm_num : (0:ℝ) < 2),le_div_iff₀ he]
  apply le_of_mul_le_mul_left _ hd
  calc
    _ ≤ D * (M * T^2 * (C * X) * 2 * Real.exp (nextRate g)) := by gcongr
    _ = C * M * ((2 * D * T^2) * Real.exp (nextRate g)) * X := by ring
    _ ≤ C * M * (Real.exp (g/5) * Real.exp (nextRate g)) * X := by gcongr
    _ = C * M * Real.exp (3*g/2) * X := by
      rw [← Real.exp_add,show g/5 + nextRate g = 3*g/2 by unfold nextRate; ring]
    _ ≤ H * X := mul_le_mul_of_nonneg_right hrate hx
    _ ≤ _ := hsize

end SarnakK.OrdinaryLaw
