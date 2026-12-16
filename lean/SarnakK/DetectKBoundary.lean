module

public import SarnakK.DetectKResonance

/-!
# The effect of one positive shift on the mean over an integer cube
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Periodic
open NumberField Malcev Hecke Lifting Interpolation PolynomialSpace
open MeasureTheory AddCircle Vertical
open scoped Classical BigOperators

local notation "𝕋" => AddCircle (1:ℝ)
local notation "μ" => @haarAddCircle 1 inferInstance

open Central
variable {ℓ L : ℕ}


theorem avg_norm {V : Type} [Fintype V] [Nonempty V] (f : V → ℂ) {B : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ B) :
    ‖𝔼 x, f x‖ ≤ B := by
  have hp : 0 < (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,div_le_iff₀ hp,mul_comm B]
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] using
    Finset.sum_le_sum (s := Finset.univ) (fun x _ => hf x)

theorem refresh (hL : 0 < L) (f : (Fin ℓ → Fin L) → ℂ) (i : Fin ℓ) :
    (𝔼 z, f z) = 𝔼 z, 𝔼 n, f (Function.update z i n) := by
  let _ : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let swap (p : (Fin ℓ → Fin L) × Fin L) := (Function.update p.1 i p.2,p.1 i)
  have h : Function.Involutive swap := by
    rintro ⟨z,n⟩
    simp [swap]
  let E : Equiv.Perm ((Fin ℓ → Fin L) × Fin L) := ⟨swap,swap,h,h⟩
  calc
    _ = 𝔼 p : (Fin ℓ → Fin L) × Fin L, f p.1 := by
      rw [← Finset.univ_product_univ,Finset.expect_product]
      simp only [Fintype.expect_const]
    _ = 𝔼 p : (Fin ℓ → Fin L) × Fin L, f (Function.update p.1 i p.2) :=
      Fintype.expect_equiv E _ _ (fun p => congrArg f (congrArg Prod.fst (h p)).symm)
    _ = _ := by rw [← Finset.univ_product_univ,Finset.expect_product]

theorem telescope (_hL : 0 < L) (f : ℕ → ℂ) (h : ∀ n, ‖f n‖ ≤ 1) :
    ‖𝔼 n : Fin L, (f (n.val+1) - f n.val)‖ ≤ 2/L := by
  rw [Fintype.expect_eq_sum_div_card,Fin.sum_univ_eq_sum_range (fun n => f (n+1)-f n),
    Finset.sum_range_sub,Fintype.card_fin,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (norm_sub_le _ _).trans ((add_le_add (h L) (h 0)).trans_eq (by norm_num))

theorem boundary (hL : 0 < L) (f : Parameters ℓ → ℂ) (h : ∀ t, ‖f t‖ ≤ 1) (i : Fin ℓ) :
    ‖(𝔼 z : Fin ℓ → Fin L, f (gridPoint z + Pi.single i 1)) -
      (𝔼 z : Fin ℓ → Fin L, f (gridPoint z))‖ ≤ 2/L := by
  let _ : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  rw [← Finset.expect_sub_distrib,refresh hL _ i]
  apply avg_norm
  intro z
  let x (n : ℕ) := Function.update (gridPoint z) i (1+(n:ℤ))
  have he (n : Fin L) : gridPoint (Function.update z i n) = x n.val := by
    funext j
    by_cases hj : j = i
    · simp [gridPoint,x,hj]
    simp [gridPoint,x,hj]
  have he' (n : Fin L) : x n.val + Pi.single i 1 = x (n.val+1) := by
    funext j
    by_cases hj : j = i
    · simp [x,hj,add_assoc]
    simp [x,hj]
  simp only [he,he']
  exact telescope hL (f ∘ x) (fun n => h _)

end SarnakK.PrimeTransfer.MarkWave.Periodic
