module

public import SarnakK.MeanKernels
public import SarnakK.TwistComparison
public import SarnakK.OrbitSize

/-!
# A denominator estimate from the twisted prime bounds

The comparison is made on the ambient set A and tested on the
retained component S. The gain in the main term is exactly the
reciprocal of the order of the quotient, with no gain or loss on
the error term. We retain the volume ratio of S in the estimate.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Frequency
open MeasureTheory SarnakK.RobustSet SarnakK.Overlap SarnakK.OrbitOrders
open scoped Classical BigOperators

variable {Ω I J G V : Type} [CommGroup G] [Fintype G] [Fintype I] [MeasurableSpace Ω]
    {μ : Measure Ω} {A S : Finset V} {E : Finset ((↥A × J) × (↥A × J))}
    {Y N C W e t : ℝ}

theorem quotient_expansion (D : EdgeData μ I E Y N C W e) (a : ↥A → G) (g : I → G)
    (T : TwistData D a g) (hY : 0 < Y) (hN : 0 < N) (hsub : S ⊆ A) (hne : S.Nonempty)
    (hmin : ∀ x ∈ S, t * N ^ 2 ≤ ((outgoing E (fun s => s.1.val) S x).card : ℝ)) :
    t ≤ (1 / Y) * (2 * e ^ 2) * W + (C / Nat.card G) * ((1 / Y) * S.card) := by
  have : Nonempty ↥S := hne.to_subtype
  have hm : 0 < 1 / Y := by positivity
  choose F hF herr using twist_estimate D a g T hY
  let U (ψ : DualLabels G) (x y : V) : ℝ :=
    if hx : x ∈ A then if hy : y ∈ A then F ψ ⟨x,hx⟩ ⟨y,hy⟩ else 0 else 0
  have hU (ψ : DualLabels G) (x y : ↥A) : U ψ x.val y.val = F ψ x y := by
    simp [U,x.property,y.property]
  let B := labelKernel E (fun s => s.1.val) S Y N
  have hrow (x : ↥S) : t ≤ (1 / Y) * ∑ y, B x y := by
    unfold B
    rw [labelKernel_row _ _ _ hY, le_div_iff₀ (sq_pos_of_pos hN)]
    exact hmin x.val x.property
  have hcard : Fintype.card (DualLabels G) = Fintype.card G :=
    (show Fintype.card (DualLabels G) = Fintype.card (Additive G) from AddChar.card_eq).trans
      (Fintype.card_congr (show Additive G ≃ G from Equiv.refl G))
  have hdom (x y : ↥S) : (Fintype.card (DualLabels G) : ℝ) * B x y ≤
      C + ∑ ψ, U ψ x.val y.val := by
    let i : ↥A := ⟨x.val,hsub x.property⟩
    let j : ↥A := ⟨y.val,hsub y.property⟩
    have h := (twisted_cover D a g T i j).trans
      (Finset.sum_le_sum (fun ψ _ => hF ψ i j))
    rw [Finset.sum_add_distrib] at h
    have hc : (∑ ψ : DualLabels G, if ψ = 0 then C else 0) = C := by simp
    rw [hc] at h
    rw [hcard]
    change (Fintype.card G : ℝ) * B x y ≤ C + ∑ ψ, U ψ i.val j.val
    simp_rw [hU]
    exact h
  have hrest (ψ : DualLabels G) (f : ↥S → ℝ) :
      |(1 / Y) * ∑ x, f x * step (1 / Y) (fun i j : ↥S => U ψ i.val j.val) f x| ≤
      (1 / Y) * (2 * e ^ 2) * W * ((1 / Y) * ∑ x, f x ^ 2) := by
    have heq : (fun i j : ↥A => U ψ i.val j.val) = F ψ := funext fun i => funext (hU ψ i)
    have h := compressed_error (ε := (1 / Y) * (2 * e ^ 2) * W) hm hm hsub (U ψ)
      (by rw [heq]; exact herr ψ) f
    simpa only [div_self hm.ne', one_mul] using h
  have h := mean_kernel_degree hm B (fun ψ i j => U ψ i.val j.val) hrow hdom hrest
  rw [Fintype.card_coe, hcard] at h
  rw [Nat.card_eq_fintype_card]
  exact h

theorem order_of_expansion (D : EdgeData μ I E Y N C W e) (a : ↥A → G) (g : I → G)
    (T : TwistData D a g) (hY : 0 < Y) (hN : 0 < N) (hsub : S ⊆ A) (hne : S.Nonempty)
    (ht : 0 ≤ t) (hsmall : 2 * ((1 / Y) * (2 * e ^ 2) * W) ≤ t)
    (hmin : ∀ x ∈ S, t * N ^ 2 ≤ ((outgoing E (fun s => s.1.val) S x).card : ℝ))
    {b d : ℕ} (horbit : b ≤ loss d * Nat.card G ^ 2) :
    (b : ℝ) * t ^ 2 ≤ (loss d : ℝ) * (2 * (C * ((1 / Y) * S.card))) ^ 2 := by
  have h := quotient_expansion D a g T hY hN hsub hne hmin
  have hn : 0 < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hs : (b : ℝ) ≤ (loss d : ℝ) * (Nat.card G : ℝ) ^ 2 := by exact_mod_cast horbit
  have hr : (Nat.card G : ℝ) * t ≤ 2 * (C * ((1 / Y) * S.card)) := by
    have hc : C / (Nat.card G : ℝ) * ((1 / Y) * S.card) =
        (C * ((1 / Y) * S.card)) / (Nat.card G : ℝ) := by ring
    rw [hc] at h
    have he := (le_div_iff₀ hn).mp (sub_le_iff_le_add'.mpr h)
    nlinarith only [he,mul_le_mul_of_nonneg_left hsmall hn.le]
  calc
    _ ≤ (loss d : ℝ) * (Nat.card G : ℝ) ^ 2 * t ^ 2 :=
      mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    _ = (loss d : ℝ) * ((Nat.card G : ℝ) * t) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) (by positivity)

end SarnakK.Frequency
