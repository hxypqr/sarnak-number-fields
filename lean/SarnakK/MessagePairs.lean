module

public import SarnakK.PosteriorCovariance

/-!
# The diagonal and off-diagonal errors of a compressed message family

Aggregate the row weights for each pair of messages on each public
atom. A diagonal budget and an off-diagonal envelope suffice. The
same set of revealed messages is used at every site.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Information
open scoped Classical

variable {B D V X : Type} [Fintype B] [Fintype D] [Fintype V] [Fintype X]
    {L : D → Type} [∀ d, Fintype (L d)] [∀ d, Nonempty (L d)]

def rowResidual (p : B → X → ℝ) (a : ∀ d, B → X → L d)
    (f : ∀ d, B → V → L d → ℝ) (G : Finset D) (b : B) (v : V) (d : D) : X → ℝ :=
  residual (p b) (a d b) (observed a b G) (f d b v)

def rowPair (p : B → X → ℝ) (a : ∀ d, B → X → L d) (f : ∀ d, B → V → L d → ℝ)
    (G : Finset D) (b : B) (v : V) (d j : D) : ℝ :=
  ∑ x, p b x * (rowResidual p a f G b v d x * rowResidual p a f G b v j x)

def drop (p : B → X → ℝ) (a : ∀ d, B → X → L d) (G : Finset D) (b : B) (d j : D) : ℝ :=
  messageEntropy p a b d G - messageEntropy p a b d (insert j G)

variable (p : B → X → ℝ) (a : ∀ d, B → X → L d)
    (hp : ∀ b x, 0 ≤ p b x) (h1 : ∀ b, ∑ x, p b x = 1)
    (f : ∀ d, B → V → L d → ℝ) (hf : ∀ d b v y, |f d b v y| ≤ 1)

include hp in
omit [Fintype B] [Fintype D] [∀ d, Nonempty (L d)] in
theorem drop_nonneg (G : Finset D) (b : B) (d j : D) : 0 ≤ drop p a G b d j := by
  have hh := meanGain_le p a hp b G j d (fun _ => 0) (fun _ => by norm_num)
  have hn : 0 ≤ meanGain p a b G j d (fun _ => 0) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hp b x) (sq_nonneg _)
  unfold drop
  linarith only [hh,hn]

include hp h1 hf in
omit [Fintype B] [Fintype D] [Fintype V] [∀ d, Nonempty (L d)] in
theorem diagonal_pair_le (G : Finset D) (b : B) (v : V) (d : D) :
    rowPair p a f G b v d d ≤ 4 := by
  calc
    _ ≤ ∑ x, p b x * 4 := by
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp b x)
      have h := residual_bound (p b) (a d b) (observed a b G) (hp b) (f d b v) (hf d b v) x
      have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs,sq] at hh
      exact hh.trans (by norm_num)
    _ = _ := by rw [← Finset.sum_mul,h1,one_mul]

include hp h1 hf in
omit [Fintype V] [Fintype B] [Fintype D] [∀ d, Nonempty (L d)] in
theorem off_diagonal_pair_le (G : Finset D) (b : B) (v : V) (d j : D) (t : ℝ) :
    2 * t * rowPair p a f G b v d j ≤ t^2 + 8 * drop p a G b d j := by
  refine cross_bound (p b) (a d b) (observed a b G) (observed a b (insert j G))
    (hp b) (h1 b) (observed_refines a b G j) (f d b v) (hf d b v)
    (rowResidual p a f G b v j) ?_ (residual_bound _ _ _ (hp b) _ (hf j b v)) t
  intro x y he
  have hj : a j b x = a j b y := congrFun he ⟨j,Finset.mem_insert_self ..⟩
  unfold rowResidual residual
  rw [hj,reading_congr _ _ _ _ (observed_refines a b G j x y he)]

def pairMass (m : B → V → D → D → ℝ) (b : B) (d j : D) : ℝ := ∑ v, m b v d j

def pairLoss (p : B → X → ℝ) (a : ∀ d, B → X → L d) (f : ∀ d, B → V → L d → ℝ)
    (G : Finset D) (m : B → V → D → D → ℝ) : ℝ :=
  ∑ j, ∑ b, ∑ d, ∑ v, m b v d j * rowPair p a f G b v d j

variable (m : B → V → D → D → ℝ) (hm : ∀ b v d j, 0 ≤ m b v d j)
    (ω : B → D → ℝ) (hw : ∀ b d, 0 ≤ ω b d)
    (hcover : ∀ b d j, d ≠ j → pairMass m b d j ≤ ω b d)

include hp h1 hf hm hw hcover in
omit [Fintype B] [Fintype D] [∀ d, Nonempty (L d)] in
theorem pair_atom (G : Finset D) (b : B) (d j : D) {t : ℝ} (ht : 0 ≤ t) :
    2 * t * (∑ v, m b v d j * rowPair p a f G b v d j) ≤
      t^2 * pairMass m b d j + 8*t * (if d = j then pairMass m b d j else 0) +
        8 * (ω b d * drop p a G b d j) := by
  have hn := drop_nonneg p a hp G b d j
  by_cases hd : d = j
  · subst j
    rw [ite_eq_left rfl]
    have hs : (∑ v, m b v d d * rowPair p a f G b v d d) ≤ pairMass m b d d * 4 := by
      unfold pairMass
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (diagonal_pair_le p a hp h1 f hf G b v d) (hm b v d d)
    have hM : 0 ≤ pairMass m b d d := Finset.sum_nonneg fun v _ => hm b v d d
    linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht),
      mul_nonneg (sq_nonneg t) hM,mul_nonneg (hw b d) hn]
  rw [ite_eq_right hd,mul_zero,add_zero]
  calc
    _ ≤ (t^2 + 8 * drop p a G b d j) * pairMass m b d j := by
      unfold pairMass
      rw [Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      linarith only [mul_le_mul_of_nonneg_left (off_diagonal_pair_le p a hp h1 f hf G b v d j t)
        (hm b v d j)]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right (hcover b d j hd) hn]

include hp h1 hf hm hw hcover in
omit [∀ d, Nonempty (L d)] in
theorem pair_loss_bound (G : Finset D) {β J : ℝ}
    (hdiag : (∑ j, ∑ b, pairMass m b j j) ≤ β)
    (htotal : (∑ j, ∑ b, ∑ d, pairMass m b d j) ≤ 1)
    (hinfo : (∑ j, ∑ b, ∑ d, ω b d * drop p a G b d j) ≤ J) :
    pairLoss p a f G m ≤ 4 * β + Real.sqrt (8 * J) := by
  let t := pairLoss p a f G m - 4 * β
  by_cases hn : t ≤ 0
  · unfold t at hn
    linarith only [hn,Real.sqrt_nonneg (8 * J)]
  have ht := (not_le.mp hn).le
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) fun b _ =>
      Finset.sum_le_sum (s := Finset.univ) fun d _ =>
        pair_atom p a hp h1 f hf m hm ω hw hcover G b d j ht
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at h
  have h' : 2*t * pairLoss p a f G m ≤ t^2 + 8*t * β + 8*J := by
    refine h.trans (add_le_add (add_le_add ?_ ?_) ?_)
    · exact (mul_le_mul_of_nonneg_left htotal (sq_nonneg t)).trans_eq (mul_one _)
    · exact mul_le_mul_of_nonneg_left hdiag (by positivity)
    · exact mul_le_mul_of_nonneg_left hinfo (by norm_num)
  have hsq : t^2 ≤ 8*J := by
    unfold t at h' ⊢
    linarith only [h']
  have hs := (Real.sqrt_le_sqrt hsq)
  rw [Real.sqrt_sq ht] at hs
  unfold t at hs
  linarith only [hs]

end SarnakK.Information
