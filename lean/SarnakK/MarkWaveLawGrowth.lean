module

public import SarnakK.MarkWaveCoordinateLaws
public import SarnakK.MarkWaveConjugate

/-!
# Growth of group laws on bounded coordinate boxes
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.CoordinateLaws
open NumberField Malcev
open scoped Classical BigOperators

variable {I : Type} [Fintype I] {G : Type} [Group G] {X : G → I → ℝ}
    {r s D : ℕ} {R δ : ℝ} {x y a b : G}

omit [Fintype I] in
theorem mono {u v : ℕ} (h : CoordinateLaws s D X) (hs : s ≤ u) (hD : D ≤ v) :
    CoordinateLaws u v X := by
  refine ⟨h.zero,fun i => ?_⟩
  obtain ⟨⟨p,hp,ha⟩,⟨q,hq,hb⟩⟩ := h.formula i
  exact ⟨⟨p,hp.mono hs hD,ha⟩,⟨q,hq.mono hs hD,hb⟩⟩

theorem product (h : CoordinateLaws s D X) (hr : Fintype.card I ≤ r) (hR : 1 ≤ R)
    (hx : ‖X x‖ ≤ R) (hy : ‖X y‖ ≤ R) :
    ‖X (x*y)‖ ≤ lawCost r s D * R^s := by
  have := zero_le_one.trans hR
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (lawCost r s D:ℝ) * R^s)).mpr
  intro j
  obtain ⟨p,hp,he⟩ := (h.formula j).2
  rw [he]
  exact polynomial_size hp (by rw [Fintype.card_sum]; exact Nat.add_le_add hr hr) hR
    (pair_norm hx hy)

theorem inverse (h : CoordinateLaws s D X) (hr : Fintype.card I ≤ r) (hR : 1 ≤ R)
    (hx : ‖X x‖ ≤ R) : ‖X (x⁻¹)‖ ≤ lawCost r s D * R^s := by
  have := zero_le_one.trans hR
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (lawCost r s D:ℝ) * R^s)).mpr
  intro j
  obtain ⟨p,hp,he⟩ := (h.formula j).1
  rw [he]
  exact polynomial_size hp (hr.trans (Nat.le_add_right _ _)) hR hx

theorem product_lip (h : CoordinateLaws s D X) (hr : Fintype.card I ≤ r) (hR : 1 ≤ R)
    (hx : ‖X x‖ ≤ R) (hy : ‖X y‖ ≤ R) (ha : ‖X a‖ ≤ R) (hb : ‖X b‖ ≤ R)
    (h₁ : ‖X x-X a‖ ≤ δ) (h₂ : ‖X y-X b‖ ≤ δ) :
    ‖X (x*y)-X (a*b)‖ ≤ lawCost r s D * R^s * δ := by
  have hd := (norm_nonneg _).trans h₁
  have := zero_le_one.trans hR
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (lawCost r s D:ℝ) * R^s * δ)).mpr
  intro j
  obtain ⟨p,hp,he⟩ := (h.formula j).2
  rw [Pi.sub_apply,he,he]
  have hi : Fintype.card (I ⊕ I) ≤ r+r := by rw [Fintype.card_sum]; exact Nat.add_le_add hr hr
  exact (polynomial_lip hp hi hR (pair_norm hx hy) (pair_norm ha hb)).trans
    (mul_le_mul_of_nonneg_left (pair_diff h₁ h₂) (by positivity))

theorem inverse_lip (h : CoordinateLaws s D X) (hr : Fintype.card I ≤ r) (hR : 1 ≤ R)
    (hx : ‖X x‖ ≤ R) (ha : ‖X a‖ ≤ R) (h₁ : ‖X x-X a‖ ≤ δ) :
    ‖X (x⁻¹)-X (a⁻¹)‖ ≤ lawCost r s D * R^s * δ := by
  have hd := (norm_nonneg _).trans h₁
  have := zero_le_one.trans hR
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (lawCost r s D:ℝ) * R^s * δ)).mpr
  intro j
  obtain ⟨p,hp,he⟩ := (h.formula j).1
  rw [Pi.sub_apply,he,he]
  exact (polynomial_lip hp (hr.trans (Nat.le_add_right r r)) hR hx ha).trans
    (mul_le_mul_of_nonneg_left h₁ (by positivity))

end SarnakK.PrimeTransfer.MarkWave.Lifting.CoordinateLaws
