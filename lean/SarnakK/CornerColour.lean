module

public import SarnakK.CornerComplete
public import SarnakK.CornerFamily

/-!
# Colouring representatives in a fixed Mal'cev chart
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open Finset NumberField DifferenceLaw
open scoped Classical BigOperators

variable {r d : ℕ} {A : Chart r}

theorem unit_interval_colour {M : ℕ} (hm : 0 < M) :
    ∃ π : ℝ → Fin (2*M+1), ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → π x = π y →
      |x-y| ≤ (M:ℝ)⁻¹ := by
  let f (x : ℝ) := (x+1)*M
  let π (x : ℝ) : Fin (2*M+1) := ⟨min ⌊f x⌋₊ (2*M),by omega⟩
  have hf (x : ℝ) (hx : |x| ≤ 1) :
      ((π x).val:ℝ) ≤ f x ∧ f x < ((π x).val:ℝ) + 1 := by
    have hx' := abs_le.mp hx
    have h₁ : 0 ≤ x+1 := by linarith
    have h₂ : x+1 ≤ 2 := by linarith
    have h₀ : 0 ≤ f x := mul_nonneg h₁ (by positivity)
    have hu : f x ≤ ↑(2*M) := by unfold f; push_cast; gcongr
    have h : ⌊f x⌋₊ ≤ 2*M := by exact_mod_cast (Nat.floor_le h₀).trans hu
    simp only [π,min_eq_left h]
    exact ⟨Nat.floor_le h₀,Nat.lt_floor_add_one _⟩
  refine ⟨π,?_⟩
  intro x y hx hy he
  have hx' := hf x hx
  have hy' := hf y hy
  rw [he] at hx'
  rw [← one_div,le_div_iff₀ (by positivity),← abs_of_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ M),
    ← abs_mul,abs_le]
  unfold f at hx' hy'
  constructor <;> linarith

theorem unit_space_colour (r : ℕ) {M : ℕ} (hm : 0 < M) :
    ∃ π : Space r → Fin ((2*M+1)^r), ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → π x = π y →
      ‖x-y‖ ≤ (M:ℝ)⁻¹ := by
  obtain ⟨φ,hφ⟩ := unit_interval_colour hm
  let e := Fintype.equivFinOfCardEq
    (show Fintype.card (Fin r → Fin (2*M+1)) = (2*M+1)^r by
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin])
  refine ⟨fun x => e (φ ∘ x),?_⟩
  intro x y hx hy he
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact hφ _ _ (by simpa using (norm_le_pi_norm x i).trans hx)
    (by simpa using (norm_le_pi_norm y i).trans hy) (congrFun (e.injective he) i)

theorem LatticeLaw.colour (ha : LatticeLaw A) :
    ∃ C : ℕ, 0 < C ∧ ∀ u : ℕ, 0 < u →
    ∃ π : Space r → Fin ((2*(C*u)+1)^r), ∀ x y, π x = π y →
      ∃ z, ‖gap A x y z‖ ≤ (u:ℝ)⁻¹ := by
  obtain ⟨c,hc,d,hd⟩ := A.displacement_modulus
  obtain ⟨C,hC⟩ := exists_nat_gt c
  have hC' : 0 < C := by exact_mod_cast hc.trans_lt hC
  choose a h using latticeAction_reduce A
  refine ⟨C,hC',?_⟩
  intro u hu
  obtain ⟨π,hπ⟩ := unit_space_colour r (Nat.mul_pos hC' hu)
  refine ⟨fun x => π (latticeAction A x (a x)),?_⟩
  intro x y he
  obtain ⟨z,hz⟩ := ha.quotient (a x) (a y)
  refine ⟨z,?_⟩
  unfold gap
  rw [← hz]
  have ht := hd (R := 1) le_rfl _ _ (h x) (h y)
  rw [one_pow,mul_one] at ht
  refine ht.trans ((mul_le_mul hC.le (hπ _ _ (h x) (h y) he)
    (norm_nonneg _) (by positivity)).trans ?_)
  rw [Nat.cast_mul,mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

end SarnakK.Malcev
