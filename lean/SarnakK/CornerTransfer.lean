module

public import SarnakK.CornerError

/-!
# A cut-correlation estimate on a partial additive embedding
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.DifferenceLaw
open Finset Filter
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] {n : ℕ}

variable {H : Type} [AddCommGroup H] {B U E : Finset G} {ρ : G →+ H}

variable [Fintype H] {L : H → G}

theorem FitsCorners.sum (h : FitsCorners B U n ρ L) (hd : PreservesDiff B ρ)
    (f w : G → ℂ) :
    ∑ y, extendZero B ρ f y * w (L y) = ∑ x ∈ B, f x * w x := by
  rw [← extendZero_sum hd (fun x => f x * w x)]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ B.image ρ
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [extendZero_apply hd f hx,extendZero_apply hd _ hx,(h x hx).1]
  have hz (g : G → ℂ) : extendZero B ρ g y = 0 := by
    by_contra hc
    exact hy (mem_image.mpr (extendZero_support hc))
  rw [hz,hz,zero_mul]

set_option maxHeartbeats 1400000 in
theorem FitsCorners.transfer (h : FitsCorners B U (n+2) ρ L) (hd : PreservesDiff B ρ)
    {f g u : G → ℂ} (hf : ∀ x ∈ B, ‖f x‖ ≤ 1) (hu : UnitTest u)
    {m : ℕ} {δ a : ℝ} (ht : CornerTable g (n+2) m δ) (hδ : 0 ≤ δ)
    (he : ∀ x ∈ B, x ∉ E → ∀ y ∈ U, ∀ z ∈ U, u (x+y-z) = u x)
    (ha : 0 ≤ a)
    (hbig : (Fintype.card H : ℝ) * ((Fintype.card (BitFace (n+2) → Fin m) : ℝ) * a) <
      gateMass (U.image ρ) ^ (n+2) *
        (|(∑ x ∈ B, f x * (u x * g x)).re| - (B.card * δ + E.card * 2))) :
    a^(2^(n+2) : ℕ) ≤ complexBoxUniformity B (n+2) f ^ (2^(n+2) : ℕ) := by
  obtain ⟨π,v,hv,hv'⟩ := ht
  let err (y : H) := massCost (B.image ρ) δ y + massCost (E.image ρ) 2 y
  have hr (y : H) : 0 ≤ err y :=
    add_nonneg (massCost_nonneg _ hδ y) (massCost_nonneg _ (by norm_num) y)
  refine le_trans ?_ (complexPower_extendZero_le hd (n+1) f)
  refine corner_direct (n := n+1) (U.image ρ) (extendZero B ρ f)
    (fun y => u (L y) * g (L y)) (u ∘ L) err (π ∘ L) v hv (fun y => hu _) ?_ ha ?_
  · intro y t hlen hy
    by_cases hyB : y ∈ B.image ρ
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hyB
      obtain ⟨w,rfl,hw⟩ := singleton_lift hy
      rw [List.length_map] at hlen
      rw [extendZero_apply hd f hx,(h x hx).1]
      unfold err
      rw [show massCost (B.image ρ) δ (ρ x) = δ from ite_eq_left (mem_image_of_mem ρ hx)]
      refine corner_scalar (hf x hx) (hu x) (hv _) ?_ (h.shift hx hlen hw hu (he x hx))
      rw [h.read hx hlen hw]
      exact hv' x w hlen
    · have hz : extendZero B ρ f y = 0 := by
        by_contra hc
        exact hyB (mem_image.mpr (extendZero_support hc))
      simpa [hz] using hr y
  · rw [h.sum hd f (fun x => u x * g x)]
    apply hbig.trans_le
    have hg : 0 ≤ gateMass (U.image ρ) := by unfold gateMass; positivity
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hg _)
    refine sub_le_sub_left ?_ _
    unfold err
    rw [sum_add_distrib]
    exact add_le_add (massCost_sum B ρ hδ) (massCost_sum E ρ (by norm_num))

end SarnakK.DifferenceLaw
