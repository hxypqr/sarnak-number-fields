module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Decay of centred functions on finite quotients

A smoothing box containing a full section of a quotient has a uniform
component of relative mass at least the cardinality ratio. Cancelling
that section at each convolution gives geometric decay. The section
may be different for every quotient.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open scoped BigOperators Classical

variable {G R : Type} [AddCommGroup G] [AddCommGroup R] [Fintype R]
    {B : Finset G} {q : G →+ R} {θ c : ℝ}

def smear (B : Finset G) (q : G →+ R) (f : R → ℝ) (x : R) :=
  𝔼 b ∈ B, f (x + q b)

def walk (B : Finset G) : ℕ → (G → ℝ) → G → ℝ
  | 0, f => f
  | n+1, f => walk B n (fun x => 𝔼 b ∈ B, f (x+b))

structure Mixes (B : Finset G) (q : G →+ R) (θ : ℝ) : Prop where
  section_in : ∃ s : R → G, (∀ r, s r ∈ B) ∧ ∀ r, q (s r) = r
  ratio : (B.card:ℝ) - Fintype.card R ≤ θ * B.card

theorem smear_centered {f : R → ℝ} (hf : ∑ r, f r = 0) :
    ∑ r, smear B q f r = 0 := by
  unfold smear
  rw [← Finset.expect_sum_comm]
  have hz (b : G) : ∑ r, f (r+q b) = 0 :=
    (Fintype.sum_equiv (Equiv.addRight (q b)) _ f (fun _ => rfl)).trans hf
  simp only [hz,Finset.expect_eq_sum_div_card,Finset.sum_const_zero,zero_div]

theorem Mixes.contract (h : Mixes B q θ) {f : R → ℝ} (hf : ∑ r, f r = 0)
    (hc : 0 ≤ c) (hb : ∀ r, |f r| ≤ c) (x : R) :
    |smear B q f x| ≤ θ * c := by
  obtain ⟨s,hs,hq⟩ := h.section_in
  let S := Finset.univ.image s
  have hi : Function.Injective s := Function.LeftInverse.injective (g := q) hq
  have hsub : S ⊆ B := Finset.image_subset_iff.mpr (fun r _ => hs r)
  have hcard : S.card = Fintype.card R := by
    unfold S
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ]
  have hB : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s 0,hs 0⟩)
  have he : ∑ b ∈ S, f (x+q b) = 0 := by
    unfold S
    rw [Finset.sum_image hi.injOn]
    simp only [hq]
    exact (Fintype.sum_equiv (Equiv.addLeft x) _ f (fun _ => rfl)).trans hf
  rw [smear,Finset.expect_eq_sum_div_card,abs_div,abs_of_pos hB,div_le_iff₀ hB,
    ← Finset.sum_sdiff hsub,he,add_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun b _ => hb (x+q b))).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset hsub,
    Nat.cast_sub (Finset.card_le_card hsub),hcard,mul_right_comm θ]
  exact mul_le_mul_of_nonneg_right h.ratio hc

theorem Mixes.walk_bound (h : Mixes B q θ) (ht : 0 ≤ θ)
    (n : ℕ) {f : R → ℝ} (hf : ∑ r, f r = 0)
    (hc : 0 ≤ c) (hb : ∀ r, |f r| ≤ c) (x : G) :
    |walk B n (fun y => f (q y)) x| ≤ θ^n * c := by
  induction n generalizing f c with
  | zero => simpa only [walk,pow_zero,one_mul] using hb (q x)
  | succ n ih =>
    have he := ih (f := smear B q f) (smear_centered hf)
      (mul_nonneg ht hc) (h.contract hf hc hb)
    simpa only [walk,smear,map_add,pow_succ,mul_assoc] using he

end SarnakK.PrimeTransfer.MarkWave
