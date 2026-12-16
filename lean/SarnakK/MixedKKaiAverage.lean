module

public import SarnakK.MixedKKaiResidue

/-!
# Weighted comparison with an exactly independent finite product measure
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


theorem finite_comparison {X Y : Type} [Fintype Y] [Nonempty Y]
    (D : Finset X) (u : X → Y) (f : Y → ℝ) (hf : ∀ y, |f y| ≤ 1)
    {V L : ℝ}
    (h : ∀ y, |((D.filter fun x => u x = y).card:ℝ) - V/Fintype.card Y| ≤
      V/Fintype.card Y * L) :
    |(∑ x ∈ D, f (u x)) - V * (𝔼 y, f y)| ≤ V * L := by
  have hc : 0 < (Fintype.card Y:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he : ∑ x ∈ D, f (u x) =
      ∑ y : Y, ((D.filter fun x => u x = y).card:ℝ) * f y := by
    calc
      _ = ∑ x ∈ D, ∑ y : Y, if u x = y then f y else 0 := by simp
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rw [he,Fintype.expect_eq_sum_div_card,mul_div_left_comm,mul_comm _ (V/_),Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have hs (y : Y) : |((D.filter fun x => u x = y).card:ℝ) * f y -
      V/Fintype.card Y * f y| ≤ V/Fintype.card Y * L := by
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf y)).trans (h y)
  refine (Finset.sum_le_sum (fun y _ => hs y)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp
  exact le_rfl

variable {I : Type} [Fintype I] {p : I → ℕ} [∀ i, Fintype (ModRing K (p i))]

theorem system_card (K : Type) [Field K] [NumberField K] (p : I → ℕ) (m : ℕ)
    [∀ i, Fintype (ModRing K (p i))] :
    Fintype.card (Systems K p m) = (∏ i, p i)^(Module.finrank ℚ K*(m+1)) := by
  unfold Systems
  rw [Fintype.card_pi,← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold CubeSpace
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,card_modRing,pow_mul,pow_succ']

theorem independent_error (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (e : Coordinates K) (b : CubeSpace (𝓞 K) m)
    {N : ℕ} (hN : (classModulus w:ℝ)*↑(∏ i, p i)*(m+1) < N)
    (f : ∀ i, CubeSpace (ModRing K (p i)) m → ℝ) (hf : ∀ i y, |f i y| ≤ 1) :
    let U := latticeDomain K (centredBox e N) w b
    let V := volume.real (classBody e w b N)
    |(∑ x ∈ U, ∏ i, f i (modCube K (p i) x)) - V * (∏ i, 𝔼 y, f i y)| ≤
      V * (loss dK m * ((classModulus w:ℝ)*↑(∏ i, p i)) / N) := by
  intro U V
  rw [← expect_prod_coords f]
  refine finite_comparison U (system K p) (fun z => ∏ i, f i (z i)) ?_ ?_
  · intro z
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hf i (z i))
  intro a
  rw [system_card,Nat.cast_pow]
  have h := class_error K hp hi e b hN a
  convert h using 1
  congr 6

end SarnakK.PrimeClasses.Kai
