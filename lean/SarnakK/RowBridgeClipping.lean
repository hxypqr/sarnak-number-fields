module

public import SarnakK.RowBridgeWeight

/-!
# One-sided concentration for unbounded marks with a second moment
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

theorem clipped_mean {X : Type} [Fintype X] [Nonempty X] (u : X → ℝ) {L θ : ℝ}
    (hL : 0 < L) (hu : (𝔼 z, u z) = 1) (h₂ : (𝔼 z, (u z)^2) ≤ θ*L) :
    1 - θ ≤ 𝔼 z, min (u z) L := by
  have hp (z : X) : u z - L⁻¹ * (u z)^2 ≤ min (u z) L := by
    refine le_min (sub_le_self _ (by positivity)) ?_
    rw [sub_le_comm,le_inv_mul_iff₀ hL]
    nlinarith only [sq_nonneg (u z - L),sq_nonneg (u z),sq_nonneg L]
  refine le_trans ?_ (Finset.expect_le_expect fun z _ => hp z)
  rw [Finset.expect_sub_distrib,hu,← Finset.mul_expect,sub_le_sub_iff_left,inv_mul_le_iff₀ hL,
    mul_comm L]
  exact h₂

theorem rowChange_mono (w f : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hf : ∀ v, 0 ≤ f v)
    {a b : V → ℝ} (hab : ∀ v, a v ≤ b v) :
    rowChange w a f ≤ rowChange w b f :=
  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_right (hab v) _) (mul_nonneg (hw v) (hf v))

theorem clipped_flags (r : ∀ i, V → Z i) (hr : ∀ i, Function.Injective (r i))
    (w : V → ℝ) (U : V → (∀ i, Z i) → ℝ) (f : J → V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hf : ∀ j v, 0 ≤ f j v) (h₄ : ∀ j v, f j v ≤ 4)
    (hU : ∀ v z, 0 ≤ U v z) {L θ : ℝ} (hL : 0 < L)
    (hb₀ : 0 ≤ b) (hb : ∀ v, w v * L ≤ b)
    (hθ : 0 ≤ θ) (hm : ∀ v, (𝔼 z, U v z) = 1)
    (h₂ : ∀ v, (𝔼 z, (U v z)^2) ≤ θ*L)
    (hdep : ∀ v z y, (∀ i, z i = r i v ↔ y i = r i v) → U v z = U v y)
    (ht : 0 < t) (hs : t * (4*b) ≤ 1/2) (pick : (∀ i, Z i) → J) :
    (𝔼 z, max 0 (-rowChange w (fun v => U v z) (f (pick z)))) ≤
      flagBudget Z (Fintype.card J) (Fintype.card V) b t (∑ v, w v) + 4*θ*∑ v, w v := by
  let T (v : V) (z : ∀ i, Z i) := min (U v z) L
  have h₁ (v) : (𝔼 z, T v z) ≤ 1 :=
    (Finset.expect_le_expect (fun z _ => min_le_left (U v z) L)).trans_eq (hm v)
  have hc (v z) : w v * T v z ≤ b :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (hw v)).trans (hb v)
  refine le_trans ?_ (weighted_flags r hr w T f hw hf h₄ (fun v z =>
    le_min (hU v z) hL.le) hb₀ hc hθ h₁ (fun v => clipped_mean _ hL (hm v) (h₂ v))
    (fun v z y h => congrArg (fun a => min a L) (hdep v z y h)) ht hs pick)
  refine Finset.expect_le_expect fun z _ => max_le (abs_nonneg _) ?_
  exact (neg_le_neg (rowChange_mono w _ hw (hf (pick z))
    (fun v => min_le_left (U v z) L))).trans (neg_le_abs _)

end SarnakK.RecordFit
