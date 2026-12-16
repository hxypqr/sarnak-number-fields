module

public import SarnakK.RowBridgePrimeTest
public import SarnakK.RowBridgeClipping

/-!
# All pairs of words on a row with the original volume normalization
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {V I J : Type} [Fintype V]
    [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J] {Z : I → Type}
    [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)] {b t : ℝ}

def rowWeight (S : Finset V) (w : V → ℝ) (x : ↥S) : ℝ :=
  w x.val / Fintype.card V

def rowTest (S : Finset V) (B : J → V → ℝ) (q : J × J) (x : ↥S) : ℝ :=
  (B q.1 x.val - B q.2 x.val)^2

omit [Fintype V] [Fintype J] [Nonempty J] in
theorem rowTest_bound (S : Finset V) (B : J → V → ℝ)
    (hB : ∀ j v, |B j v| ≤ 1) (q : J × J) (x : ↥S) : rowTest S B q x ≤ 4 := by
  have h := (abs_sub (B q.1 x.val) (B q.2 x.val)).trans
    (add_le_add (hB _ _) (hB _ _))
  unfold rowTest
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by norm_num)

theorem rowWeight_sum (S : Finset V) (w : V → ℝ) (hS : ∀ x ∉ S, w x = 0) :
    (∑ x : ↥S, rowWeight S w x) = 𝔼 x, w x := by
  unfold rowWeight
  rw [← Finset.sum_div,Finset.sum_coe_sort S w,
    Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => hS x hx),
    Fintype.expect_eq_sum_div_card]

omit [Fintype J] [Nonempty J] in
theorem rowChange_loss (S : Finset V) (w a : V → ℝ) (hS : ∀ x ∉ S, w x = 0)
    (B : J → V → ℝ) (q : J × J) :
    rowChange (rowWeight S w) (fun x => a x.val) (rowTest S B q) =
      loss (fun x => w x * a x) (B q.1) (B q.2) - loss w (B q.1) (B q.2) := by
  let f (x : V) := (w x * a x * (B q.1 x - B q.2 x)^2 -
    w x * (B q.1 x - B q.2 x)^2)
  unfold loss sites
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,← sub_div,
    ← Finset.sum_sub_distrib]
  change _ = (∑ x, f x) / (Fintype.card V : ℝ)
  have hf (x : V) (_ : x ∈ Finset.univ) (hx : x ∉ S) : f x = 0 := by simp [f,hS x hx]
  rw [← Finset.sum_subset (Finset.subset_univ S) hf,← Finset.sum_coe_sort S f,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold rowWeight rowTest f
  ring

theorem max_table {X : Type} [Fintype X] (F : X → J → ℝ) {C : ℝ}
    (h : ∀ pick : X → J, (𝔼 x, F x (pick x)) ≤ C) :
    ∃ H : X → ℝ, (𝔼 x, H x) ≤ C ∧ ∀ x j, F x j ≤ H x := by
  have he (x : X) : ∃ i, ∀ j, F x j ≤ F x i := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (F x) Finset.univ_nonempty
    exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩
  choose p hp using he
  exact ⟨fun x => F x (p x),h p,hp⟩

end SarnakK.RecordFit
