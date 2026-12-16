module

public import SarnakK.EntropySelection
public import SarnakK.Hellinger

/-!
# Entropy of messages on finite public fibers

States of zero probability need no conditional distribution. The
posterior is normalized on every fiber sampled with positive mass.
The number of possible outputs of each message bounds its conditional
entropy for every set of revealed messages.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Information
open scoped Classical

variable {A X : Type} [Fintype A] [Fintype X]

def entropy (p : A → ℝ) : ℝ := -∑ i, p i * Real.log (p i)

theorem entropy_bounds [Nonempty A] (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    0 ≤ entropy p ∧ entropy p ≤ Real.log (Fintype.card A) := by
  constructor
  · apply neg_nonneg.mpr
    refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp i) ?_
    exact Real.log_nonpos (hp i)
      ((Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_univ i)).trans_eq h1)
  let n : ℝ := Fintype.card A
  have hn : 0 < n := by unfold n; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hm : ∑ i, p i = ∑ _i : A, n⁻¹ := by
    rw [h1,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (mul_inv_cancel₀ hn.ne').symm
  have h := hellinger_le_kl Finset.univ p (fun _ => n⁻¹) (fun i _ => hp i)
    (fun _ _ => (inv_pos.mpr hn).le) (fun _ _ _ => inv_pos.mpr hn) hm
  have hk : 0 ≤ ∑ i, p i * Real.log (p i / n⁻¹) :=
    le_trans (Finset.sum_nonneg fun i _ => sq_nonneg _) h
  have he : (∑ i, p i * Real.log (p i / n⁻¹)) = -entropy p + Real.log n := by
    unfold entropy
    rw [neg_neg,← one_mul (Real.log n),← h1,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (hp i).eq_or_lt with hi | hi
    · simp [← hi]
    rw [div_inv_eq_mul,Real.log_mul hi.ne' hn.ne',mul_add]
  rw [he] at hk
  change entropy p ≤ Real.log n
  linarith only [hk]

variable {O : Type}

def fiberMass (p : X → ℝ) (o : X → O) (x : X) : ℝ :=
  ∑ y, if o y = o x then p y else 0

def posterior (p : X → ℝ) (a : X → A) (o : X → O) (x : X) (v : A) : ℝ :=
  (∑ y, if o y = o x then (if a y = v then p y else 0) else 0) / fiberMass p o x

theorem fiberMass_pos (p : X → ℝ) (o : X → O) (hp : ∀ y, 0 ≤ p y)
    {x : X} (hx : 0 < p x) : 0 < fiberMass p o x := by
  have h : (if o x = o x then p x else 0) ≤ fiberMass p o x :=
    Finset.single_le_sum (f := fun y => if o y = o x then p y else 0)
      (fun y _ => by split <;> first | exact hp y | exact le_rfl) (Finset.mem_univ x)
  exact hx.trans_le (by simpa using h)

theorem posterior_law (p : X → ℝ) (a : X → A) (o : X → O) (hp : ∀ y, 0 ≤ p y)
    {x : X} (hx : 0 < p x) :
    (∀ v, 0 ≤ posterior p a o x v) ∧ ∑ v, posterior p a o x v = 1 := by
  have hn (P : Prop) [Decidable P] {u : ℝ} (hu : 0 ≤ u) : 0 ≤ if P then u else 0 := by
    split <;> first | assumption | exact le_rfl
  have hpos := fiberMass_pos p o hp hx
  constructor
  · exact fun v => div_nonneg (Finset.sum_nonneg fun y _ =>
      hn _ (hn _ (hp y))) hpos.le
  unfold posterior
  rw [← Finset.sum_div,Finset.sum_comm]
  refine (div_eq_one_iff_eq hpos.ne').mpr ?_
  unfold fiberMass
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : o y = o x <;> simp [hy]

def conditionalEntropy (p : X → ℝ) (a : X → A) (o : X → O) : ℝ :=
  ∑ x, p x * entropy (posterior p a o x)

theorem conditionalEntropy_bounds [Nonempty A] (p : X → ℝ) (a : X → A) (o : X → O)
    (hp : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1) :
    0 ≤ conditionalEntropy p a o ∧ conditionalEntropy p a o ≤ Real.log (Fintype.card A) := by
  have h (x : X) (hx : 0 < p x) :=
    entropy_bounds _ (posterior_law p a o hp hx).1 (posterior_law p a o hp hx).2
  constructor
  · refine Finset.sum_nonneg fun x _ => ?_
    rcases (hp x).eq_or_lt with he | he
    · rw [← he,zero_mul]
    exact mul_nonneg he.le (h x he).1
  calc
    _ ≤ ∑ x, p x * Real.log (Fintype.card A) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rcases (hp x).eq_or_lt with he | he
      · rw [← he,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (h x he).2 he.le
    _ = _ := by rw [← Finset.sum_mul,h1,one_mul]

variable {B D : Type} [Fintype B] [Fintype D]
    {L : D → Type} [∀ d, Fintype (L d)] [∀ d, Nonempty (L d)]

def messageEntropy (p : B → X → ℝ) (a : ∀ d, B → X → L d) (b : B) (d : D) (G : Finset D) : ℝ :=
  conditionalEntropy (p b) (a d b) (fun x => fun i : ↥G => a i.val b x)

/-- One deterministic subset works after averaging over the public atoms.
The information term is written as a drop in conditional entropy. -/
theorem finite_message_selection (p : B → X → ℝ) (a : ∀ d, B → X → L d)
    (hp : ∀ b x, 0 ≤ p b x) (h1 : ∀ b, ∑ x, p b x = 1)
    (ω : B → D → ℝ) (hw : ∀ b d, 0 ≤ ω b d)
    (c : D → ℝ) (hc : ∀ d, Real.log (Fintype.card (L d)) ≤ c d)
    {θ : ℝ} (ht : 0 < θ) :
    ∃ G : Finset D, (∑ d ∈ G, c d) ≤ θ * ∑ d, c d ∧
      (∑ j, ∑ b, ∑ d, ω b d * (messageEntropy p a b d G -
        messageEntropy p a b d (insert j G))) ≤ (∑ b, ∑ d, ω b d * c d) / θ := by
  have hb (b : B) (d : D) (G : Finset D) :=
    conditionalEntropy_bounds (p b) (a d b) (fun x => fun i : ↥G => a i.val b x) (hp b) (h1 b)
  have hc' (d : D) : 0 ≤ c d := by
    apply le_trans _ (hc d)
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ Fintype.card (L d) from Fintype.card_pos)
  exact select_messages ω (messageEntropy p a) c hw hc'
    (fun b d G => (hb b d G).1) (fun b d => (hb b d ∅).2.trans (hc d)) ht

end SarnakK.Information
