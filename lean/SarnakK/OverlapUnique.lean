module

public import SarnakK.OverlapGeometry

/-!
# Uniqueness at fixed labels in a separated class of centres

For a common anchor and fixed second label, two overlaps give a
bound on the difference of the two other centres. The lower norm
bound concerns the anchor label. A separation strictly larger than
the resulting diameter suffices within one class.
-/

@[expose] public section
namespace SarnakK
open scoped NumberField

variable {K : Type} [Field K]
variable {p q z w t m n : 𝓞 K} {Q h r H : ℝ}

theorem overlap_unique (hr : 0 < r) (hq : ∀ φ : K →+* ℂ, r ≤ ‖φ (q : K)‖)
    (hgap : 4 * Q * h < r * H)
    (hsep : w ≠ t → ∃ φ : K →+* ℂ, H ≤ ‖φ (w : K) - φ (t : K)‖)
    (hw : ∀ φ : K →+* ℂ,
      ‖φ ((p*z : 𝓞 K) : K) - φ ((q*w : 𝓞 K) : K)‖ ≤ 2 * Q * h)
    (ht : ∀ φ : K →+* ℂ,
      ‖φ ((p*z : 𝓞 K) : K) - φ ((q*t : 𝓞 K) : K)‖ ≤ 2 * Q * h) :
    w = t := by
  by_contra hne
  obtain ⟨φ,hφ⟩ := hsep hne
  apply hgap.not_ge
  let a := φ ((p*z : 𝓞 K) : K)
  let b := φ ((q*w : 𝓞 K) : K)
  let c := φ ((q*t : 𝓞 K) : K)
  calc
    r * H ≤ r * ‖φ (w : K) - φ (t : K)‖ := mul_le_mul_of_nonneg_left hφ hr.le
    _ ≤ ‖φ (q : K)‖ * ‖φ (w : K) - φ (t : K)‖ :=
      mul_le_mul_of_nonneg_right (hq φ) (norm_nonneg _)
    _ = ‖b - c‖ := by
      change _ = ‖φ ((q : K) * w) - φ ((q : K) * t)‖
      rw [← norm_mul, mul_sub, map_mul, map_mul]
    _ = ‖(a - c) - (a - b)‖ := by rw [show a - c - (a - b) = b - c by abel]
    _ ≤ ‖a - c‖ + ‖a - b‖ := norm_sub_le _ _
    _ ≤ 2 * Q * h + 2 * Q * h := add_le_add (ht φ) (hw φ)
    _ = 4 * Q * h := by ring

/-- The two common preimages need not coincide. -/
theorem overlap_unique_of_witnesses (hr : 0 < r) (hq : ∀ φ : K →+* ℂ, r ≤ ‖φ (q : K)‖)
    (hgap : 4 * Q * h < r * H)
    (hsep : w ≠ t → ∃ φ : K →+* ℂ, H ≤ ‖φ (w : K) - φ (t : K)‖)
    (hpU : ∀ φ : K →+* ℂ, ‖φ (p : K)‖ ≤ Q)
    (hqU : ∀ φ : K →+* ℂ, ‖φ (q : K)‖ ≤ Q)
    (hzm : ∀ φ : K →+* ℂ, ‖φ ((q*m : 𝓞 K) : K) - φ (z : K)‖ ≤ h)
    (hwm : ∀ φ : K →+* ℂ, ‖φ ((p*m : 𝓞 K) : K) - φ (w : K)‖ ≤ h)
    (hzn : ∀ φ : K →+* ℂ, ‖φ ((q*n : 𝓞 K) : K) - φ (z : K)‖ ≤ h)
    (htn : ∀ φ : K →+* ℂ, ‖φ ((p*n : 𝓞 K) : K) - φ (t : K)‖ ≤ h) :
    w = t :=
  overlap_unique hr hq hgap hsep (overlap_geometry hpU hqU hzm hwm)
    (overlap_geometry hpU hqU hzn htn)

/-- In the notation of the overlap graph, two active ordered pairs
from the same anchor with identical second label have equal second
centres whenever the separation hypothesis holds for those centres. -/
theorem overlap_unique_of_support {α X : Type} (v : α → X → ℂ)
    (P Z : α → 𝓞 K) (M : X → 𝓞 K)
    (hr : 0 < r) (hl : ∀ i, ∀ φ : K →+* ℂ, r ≤ ‖φ (P i : K)‖)
    (hu : ∀ i, ∀ φ : K →+* ℂ, ‖φ (P i : K)‖ ≤ Q)
    (hgap : 4 * Q * h < r * H)
    (hs : ∀ i x, v i x ≠ 0 → ∀ φ : K →+* ℂ,
      ‖φ ((P i * M x : 𝓞 K) : K) - φ (Z i : K)‖ ≤ h)
    {a b c : α} (hbc : P b = P c)
    (hsep : Z b ≠ Z c → ∃ φ : K →+* ℂ, H ≤ ‖φ (Z b : K) - φ (Z c : K)‖)
    (hab : ∃ x, v a x ≠ 0 ∧ v b x ≠ 0)
    (hac : ∃ x, v a x ≠ 0 ∧ v c x ≠ 0) :
    Z b = Z c := by
  obtain ⟨x,hax,hbx⟩ := hab
  obtain ⟨y,hay,hcy⟩ := hac
  refine overlap_unique_of_witnesses hr (hl a) hgap hsep (hu b) (hu a)
    (hs a x hax) (hs b x hbx) (hs a y hay) ?_
  rw [hbc]
  exact hs c y hcy

end SarnakK
