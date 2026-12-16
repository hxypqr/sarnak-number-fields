module

public import SarnakK.RowSignTerminal

/-!
# Uniform operator bounds along arbitrary labelled walks
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Overlap ColourMatrix OrbitOrders Matrix
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
    {I P S : Finset (𝓞 K)} {G : Arcs I P}
    {ι : Type} [Fintype ι] [DecidableEq ι] {A : 𝓞 K → Matrix ι ι ℤ} {d : ℕ}

structure Growth (A : 𝓞 K → Matrix ι ι ℤ) (P : Finset (𝓞 K)) (d : ℕ) (B : ℝ) : Prop where
  colour : ColourMatrix A d
  one : 1 ≤ B
  upper : ∀ p ∈ P, ∀ v, ‖applyReal (A p) v‖ ≤ B * ‖v‖
  lower : ∀ p ∈ P, ∀ v, ‖v‖ ≤ 2⁻¹ * ‖applyReal (A p) v‖

variable {B : ℝ}

omit [NumberField K] in
theorem Growth.walk (h : Growth A P d B) (l : List (𝓞 K)) (hl : ∀ p ∈ l, p ∈ P)
    (v : ι → ℝ) :
    ‖applyReal (A l.prod) v‖ ≤ B^l.length * ‖v‖ ∧
    ‖v‖ ≤ (2⁻¹:ℝ)^l.length * ‖applyReal (A l.prod) v‖ := by
  induction l with
  | nil => simp [h.colour.one,applyReal]
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    have h₁ := h.upper p hp (applyReal (A l.prod) v)
    have h₂ := h.lower p hp (applyReal (A l.prod) v)
    obtain ⟨hu,hl'⟩ := ih fun q hq => hl q (List.mem_cons_of_mem p hq)
    rw [List.length_cons,List.prod_cons,h.colour.mul,applyReal_mul]
    constructor
    · rw [pow_succ',mul_assoc]
      exact h₁.trans (mul_le_mul_of_nonneg_left hu (zero_le_one.trans h.one))
    rw [pow_succ,mul_assoc]
    exact hl'.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))

omit [NumberField K] in
theorem Growth.entry (h : Growth A P d B) (l : List (𝓞 K)) (hl : ∀ p ∈ l, p ∈ P)
    (i j : ι) : |(A l.prod i j:ℝ)| ≤ B^l.length := by
  let v : ι → ℝ := fun k => if k = j then 1 else 0
  have hv : ‖v‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
    unfold v
    split <;> simp
  have he : applyReal (A l.prod) v i = (A l.prod i j:ℝ) := by
    simp [applyReal,v,Matrix.mulVec,dotProduct]
  rw [← he,← Real.norm_eq_abs]
  have hb := zero_le_one.trans h.one
  exact (norm_le_pi_norm _ i).trans ((h.walk l hl v).1.trans
    (mul_le_of_le_one_right (by positivity) hv))

/-- Scalar determinant and column budgets. The walk length is ℓ
and k is the number of successful prime lifts. -/
def Budget (r ℓ k : ℕ) (B D W E : ℝ) : Prop :=
  let Y := 2 * B^(ℓ+ℓ)
  let H := B^(ℓ+ℓ) * E
  let Δ := detCost r Y
  let u := columnCost r ℓ Y H
  Δ ≤ D ∧ u ≤ W ∧ Δ^2 * ((2⁻¹:ℝ)^k * (H + B*u + B*u)) < 1

omit [NumberField K] in
theorem Growth.finalBounds (h : Growth A P d B)
    {D W E : ℝ} {ℓ : ℕ}
    (l : List (𝓞 K)) (hl : ∀ p ∈ l, p ∈ P)
    (err : 𝓞 K → 𝓞 K × 𝓞 K → ι → ℝ)
    (he : ∀ x, ∀ f ∈ primeRow G S x, ‖err x f‖ ≤ E)
    (hb : Budget (Fintype.card ι) ℓ l.length B D W E) :
    FinalBounds A P l.prod ℓ D W err G S := by
  have h₁ := h.one
  have h₂ : 1 ≤ B^(ℓ+ℓ) := one_le_pow₀ h₁
  refine ⟨2*B^(ℓ+ℓ),(2⁻¹:ℝ)^l.length,B,B^(ℓ+ℓ)*E,by linarith,by positivity,
    zero_le_one.trans h₁,?_,h.upper,fun v => (h.walk l hl v).2,?_,hb⟩
  · intro R T hr ht hr' ht' i j
    have hu := h.entry R hr' i j
    have hv := h.entry T ht' i j
    rw [hr] at hu
    rw [ht] at hv
    rw [Matrix.sub_apply,Int.cast_sub,two_mul]
    exact (abs_sub _ _).trans (add_le_add hu hv)
  intro R hr hr' x f hf
  exact (h.walk R hr' _).1.trans
    (mul_le_mul (pow_le_pow_right₀ h₁ hr.le) (he x f hf) (norm_nonneg _) (zero_le_one.trans h₂))

end SarnakK.SimLift
