module

public import SarnakK.RowBridgeSamples
public import SarnakK.RowBridgeBernstein

/-!
# Adaptive concentration on rows with distinct residues
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {V I X J : Type} [Fintype V] [Fintype X] [Nonempty X]
    [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J] {Z : I → Type}
    [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)] {b t : ℝ}

theorem centredSum_bound (g : V → X → ℝ) (h₀ : ∀ v z, 0 ≤ g v z)
    (hb : ∀ v z, g v z ≤ b) (u : V → X) :
    |centredSum g u| ≤ (Fintype.card V : ℝ) * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (v : V) : |g v (u v) - 𝔼 x, g v x| ≤ b := by
    have hm : (𝔼 x, g v x) ≤ b := Finset.expect_le Finset.univ_nonempty fun x _ => hb v x
    have hl : 0 ≤ 𝔼 x, g v x := Finset.expect_nonneg fun x _ => h₀ v x
    rw [abs_le]
    constructor <;> linarith only [h₀ v (u v),hb v (u v),hm,hl]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun v _ => h v)

set_option maxHeartbeats 800000 in
theorem adaptive_flags (r : ∀ i, V → Z i) (hr : ∀ i, Function.Injective (r i))
    (g : J → V → (∀ i, Z i) → ℝ) (m : V → ℝ)
    (h₀ : ∀ j v z, 0 ≤ g j v z) (hb₀ : 0 ≤ b) (hb : ∀ j v z, g j v z ≤ b)
    (hm : ∀ j v, (𝔼 z, g j v z) ≤ m v)
    (hdep : ∀ j v z y, (∀ i, z i = r i v ↔ y i = r i v) → g j v z = g j v y)
    (ht : 0 < t) (hs : t * b ≤ 1/2) (pick : (∀ i, Z i) → J) :
    (𝔼 z, |centredSum (g (pick z)) (fun _ => z)|) ≤
      (Real.log (2 * Fintype.card J) + 2*t^2*b*∑ v, m v) / t +
      ∑ i, 4 * (Fintype.card V * b) *
        ((Fintype.card V : ℝ) ^ 2 / (Fintype.card (Z i) : ℝ) ^ 2) := by
  have hex (u : V → ∀ i, Z i) : ∃ j : J, ∀ k, |centredSum (g k) u| ≤ |centredSum (g j) u| := by
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
      (fun k => |centredSum (g k) u|) Finset.univ_nonempty
    exact ⟨j,fun k => hj k (Finset.mem_univ k)⟩
  choose best hbest using hex
  let F (u : V → ∀ i, Z i) := |centredSum (g (best u)) u|
  have hF (u) : |F u| ≤ (Fintype.card V : ℝ) * b := by
    unfold F
    rw [abs_abs]
    exact centredSum_bound _ (h₀ _) (hb _) _
  have hd (u w : V → ∀ i, Z i) (h : ∀ v i, u v i = r i v ↔ w v i = r i v) : F u = F w := by
    have he (j : J) : centredSum (g j) u = centredSum (g j) w := by
      exact Finset.sum_congr rfl fun v _ => congrArg (· - 𝔼 x, g j v x) (hdep j v _ _ (h v))
    unfold F
    exact le_antisymm ((congrArg abs (he (best u))).trans_le (hbest w _))
      ((congrArg abs (he (best w)).symm).trans_le (hbest u _))
  have he := replace_samples r hr F (by positivity : 0 ≤ (Fintype.card V : ℝ) * b) hF hd
  have hg := centredSum_max g m h₀ hb hm ht hs best
  refine (Finset.expect_le_expect (fun z _ => hbest (fun _ => z) (pick z))).trans ?_
  exact (sub_le_iff_le_add'.mp (abs_le.mp he).2).trans (add_le_add hg le_rfl)

end SarnakK.RecordFit
