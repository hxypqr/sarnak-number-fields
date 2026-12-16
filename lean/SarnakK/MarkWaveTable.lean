module

public import SarnakK.MarkWaveUnion

/-!
# Testing arbitrary observables on one finite partition

Only the frequencies of partition cells are tested. This controls
every choice of bounded values on the cells and every function with
a sufficiently accurate one-sided approximation in the global mean.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Filter
open scoped Classical BigOperators

variable {V D L : Type} [Fintype V] [Fintype L] {R : D → Type} {q : ∀ d, V → R d}
    {f : V → ℝ} {π : V → L} {b ε η : ℝ}

def indicator (π : V → L) (l : L) (v : V) : ℝ := if π v = l then 1 else 0

def TableGood (π : V → L) (q : ∀ d, V → R d) (d : D) (r : R d) (ε : ℝ) : Prop :=
  ∀ l, ¬ bad q (indicator π l) ε d r

omit [Fintype V] in
theorem table_linear {X : Type} [Fintype X] (t : X → V) (π : V → L) (a : L → ℝ) :
    ∑ x, a (π (t x)) = ∑ l, a l * ∑ x, indicator π l (t x) := by
  simp only [Finset.mul_sum,indicator,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_comm (s := (Finset.univ : Finset L))]
  simp

variable {d : D} {r : R d}

theorem TableGood.values (h : TableGood π q d r ε) (a : L → ℝ)
    (ha : ∀ l, |a l| ≤ b) :
    |(∑ x : Slice q d r, a (π x.val)) - fraction q d r * ∑ v, a (π v)| ≤
      Fintype.card L * (b * (ε * size q d r)) := by
  have he (l : L) := good_row d r (h l)
  rw [table_linear (fun x : Slice q d r => x.val) π a,table_linear (fun x : V => x) π a,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => b * (ε * size q d r)) ?_).trans_eq ?_
  · intro l _
    rw [mul_left_comm (fraction q d r),← mul_sub,abs_mul]
    exact mul_le_mul (ha l) (he l) (abs_nonneg _) ((abs_nonneg _).trans (ha l))
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

def Majorized (π : V → L) (f : V → ℝ) (b η : ℝ) : Prop :=
  ∃ a : L → ℝ, (∀ l, |a l| ≤ b) ∧ (∀ v, f v ≤ a (π v)) ∧
    ∑ v, a (π v) ≤ ∑ v, f v + η * Fintype.card V

theorem TableGood.majorant [Nonempty V] (h : TableGood π q d r ε)
    (hf : Majorized π f b η) :
    ∑ x : Slice q d r, f x.val ≤ fraction q d r * ∑ x, f x +
      (η + Fintype.card L * b * ε) * size q d r := by
  obtain ⟨a,ha,hm,he⟩ := hf
  have h₁ := (le_abs_self _).trans (h.values a ha)
  have h₂ := mul_le_mul_of_nonneg_left he (fraction_nonneg q d r)
  have h₃ : fraction q d r * Fintype.card V = size q d r :=
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  rw [mul_add,← mul_assoc,mul_right_comm _ η,h₃] at h₂
  refine (Finset.sum_le_sum (fun x _ => hm x.val)).trans ?_
  linarith only [h₁,h₂]

end SarnakK.PrimeTransfer.MarkWave
