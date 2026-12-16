module

public import SarnakK.MarkVariance
public import SarnakK.RecordFit

/-!
# Repeated top primes in different suffix boxes

Push the random choice of a box, followed by a uniform choice in that
box, to a single family of distinct prime labels. The second moment
is charged to the total probability of each prime over all its boxes.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open RecordFit
open scoped Classical BigOperators

variable {B L : Type} [Fintype B] [Fintype L] [DecidableEq L]
    {T : B → Type} [∀ b, Fintype (T b)] (α : B → ℝ) (f : ∀ b, T b → L)

def bandAtom (l : L) : ℝ :=
  ∑ b, α b * 𝔼 i, if f b i = l then (1 : ℝ) else 0

omit [Fintype L] in
theorem bandAtom_nonneg (ha : ∀ b, 0 ≤ α b) (l : L) : 0 ≤ bandAtom α f l :=
  Finset.sum_nonneg fun b _ => mul_nonneg (ha b)
    (Finset.expect_nonneg fun i _ => by split <;> norm_num)

theorem bandAtom_sum (g : L → ℝ) :
    ∑ l, bandAtom α f l * g l = ∑ b, α b * 𝔼 i, g (f b i) := by
  simp only [bandAtom,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [mul_assoc,← Finset.mul_sum,Finset.expect_mul,← Finset.expect_sum_comm]
  simp

variable [∀ b, Nonempty (T b)] {Z : L → Type} [∀ l, Fintype (Z l)]
    [∀ l, Nonempty (Z l)] (r : ∀ l, Z l)

theorem bandAtom_mass (hm : ∑ b, α b = 1) : ∑ l, bandAtom α f l = 1 := by
  simpa only [mul_one,Fintype.expect_const,hm] using bandAtom_sum α f (fun _ => 1)

omit [∀ b, Nonempty (T b)] [∀ l, Nonempty (Z l)] in
theorem bandAtom_mix (z : ∀ l, Z l) :
    ∑ b, α b * (𝔼 i, RecordFit.hit r (f b i) (z (f b i))) = mixture (bandAtom α f) r z :=
  (bandAtom_sum α f (fun l => RecordFit.hit r l (z l))).symm

theorem bandAtom_variance (hm : ∑ b, α b = 1) (ha : ∀ b, 0 ≤ α b)
    {δ : ℝ} (hd : ∀ l, bandAtom α f l * Fintype.card (Z l) ≤ δ) :
    (𝔼 z, (mixture (bandAtom α f) r z - 1)^2) ≤ δ := by
  have h := mixture_second _ r (bandAtom_mass α f hm) (bandAtom_nonneg α f ha) hd
  have h' := mixture_mean _ r (bandAtom_mass α f hm)
  simp only [sub_sq,mul_one,one_pow,Finset.expect_add_distrib,Finset.expect_sub_distrib,
    Fintype.expect_const,← Finset.mul_expect,h']
  linarith only [h]

def deletedMean {I : Type} [Fintype I] (k : I → ℝ) : ℝ :=
  𝔼 i, (1 + others k i)

theorem deletedMean_le {I : Type} [Fintype I] [Nonempty I] (k : I → ℝ) (hk : ∀ i, 0 ≤ k i) :
    deletedMean k ≤ 1 + (𝔼 j, k j) := by
  refine le_trans ?_ (Fintype.expect_const (ι := I) _).le
  refine Finset.expect_le_expect fun i _ => add_le_add le_rfl ?_
  refine Finset.expect_le_expect fun j _ => ?_
  split
  · exact hk j
  · exact le_rfl

omit [∀ l, Nonempty (Z l)] in
theorem bandAtom_omit (hm : ∑ b, α b = 1) (ha : ∀ b, 0 ≤ α b) (z : ∀ l, Z l) :
    ∑ b, α b * deletedMean (fun j : T b => RecordFit.hit r (f b j) (z (f b j))) ≤
      1 + mixture (bandAtom α f) r z := by
  rw [← bandAtom_mix]
  have he (b : B) := deletedMean_le (fun j : T b => RecordFit.hit r (f b j) (z (f b j)))
    (fun _ => by unfold RecordFit.hit RecordFit.residueHit; split <;> positivity)
  refine (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (he b) (ha b)).trans_eq ?_
  simp only [mul_add,mul_one,Finset.sum_add_distrib,hm]

end SarnakK.OrdinaryLaw
