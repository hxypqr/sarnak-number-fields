module

public import SarnakK.RaisingBridgeSlideSum
public import SarnakK.TotalPair

/-!
# Averaging the frozen harmonic pair over all displacements

For a fixed displacement the change of variable from the test site
to the sliding origin is injective on the whole ring. Averaging over
all displacements therefore gives a full box of observations at
each origin, with no overlap constant.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {P Q : Finset (𝓞 K)} {j : ℕ} {F : 𝓞 K → ℂ}

def freezeAt (v : 𝓞 K) (F : 𝓞 K → ℂ) (x : 𝓞 K) : ℂ :=
  (OrdinaryLaw.mass x / OrdinaryLaw.mass (x-v)) • F x

theorem totalPair_freeze (P Q : Finset (𝓞 K)) (j : ℕ)
    {Z : Finset (𝓞 K)} (v : 𝓞 K) (hm : ∀ x, F x ≠ 0 → 0 < OrdinaryLaw.mass x)
    (hs : ∀ x, F x ≠ 0 → x-v ∈ Z) :
    totalPair P Q j (freezeAt v F) =
      (∑ z ∈ Z, level P (orderedMass Q 1) j (z+v) * F (z+v) / normN z).re := by
  have hout : ∀ x ∉ Z.image (·+v), freezeAt v F x = 0 := by
    intro x hx
    have hz : F x = 0 := by
      by_contra h
      exact hx (Finset.mem_image.mpr ⟨x-v,hs _ h,sub_add_cancel _ _⟩)
    simp [freezeAt,hz]
  rw [totalPair_eq _ _ _ _ _ hout,harmonic,Finset.sum_image (add_left_injective v).injOn]
  refine congrArg Complex.re (Finset.sum_congr rfl fun z _ => ?_)
  by_cases h : F (z+v) = 0
  · simp [freezeAt,h]
  have hx : (OrdinaryLaw.mass (z+v) : ℂ) ≠ 0 := by exact_mod_cast (hm _ h).ne'
  have he (x : 𝓞 K) : normN x = (OrdinaryLaw.mass x : ℂ) := by
    rw [normN,OrdinaryLaw.mass,Complex.ofReal_natCast]
  rw [freezeAt,Complex.real_smul,Complex.ofReal_div,add_sub_cancel_right,he,he]
  field_simp

set_option maxHeartbeats 950000 in
theorem slide_pair {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {k h : ℕ}
    {L Y X δ L' ε : ℝ}
    (hb : SlideBound e S (k+2*dK) (level P (orderedMass Q 1) j) L X h δ)
    (ha : AffineStable S) (hh : 0 < h) (hL : 0 < L) (hX : 0 < X)
    (hF : F ∈ cutMesh e S k L' Y h)
    (hm : ∀ x, F x ≠ 0 → 0 < OrdinaryLaw.mass x)
    (hs : ∀ x, F x ≠ 0 → ∀ v ∈ cube e h, x-v ∈ annulus K L X)
    (herr : ∀ v ∈ cube e h, |totalPair P Q j (F-freezeAt v F)| ≤ ε) :
    |totalPair P Q j F| ≤ ε + slideLoss e L * δ := by
  let T := totalPair P Q j
  let f := level P (orderedMass Q 1) j
  let C := ↥(cube e h)
  let b (v : C) := T (freezeAt v.val F)
  have hs' : (Function.support F).Finite := by
    let v : C := ⟨_,OrdinaryLaw.tile_position e hh 0⟩
    apply ((annulus K L X).image (·+v.val)).finite_toSet.subset
    exact fun x hx => Finset.mem_image.mpr ⟨x-v.val,hs x hx _ v.property,sub_add_cancel _ _⟩
  have h₁ (v : C) : |T F-b v| ≤ ε := by
    have hu : (Function.support (freezeAt v.val F)).Finite := by
      apply hs'.subset
      intro x hx h
      exact hx (by simp [freezeAt,h])
    rw [show T F-b v = totalPair P Q j (F-freezeAt v.val F) from
      (totalPair_sub P Q j _ _ hs' hu).symm]
    exact herr _ v.property
  have hc : (Fintype.card C : ℝ) = (h : ℝ)^dK := by
    rw [Fintype.card_coe,card_cube,Nat.cast_pow]
  have h₂ : |∑ v, b v| ≤ (h : ℝ)^dK * (slideLoss e L * δ) := by
    have he (v : C) : b v =
        (∑ z ∈ annulus K L X, f (z+v.val) * F (z+v.val) / normN z).re :=
      totalPair_freeze P Q j _ hm (fun x hx => hs x hx _ v.property)
    simp only [he,← Complex.re_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_div]
    exact (Complex.abs_re_le_norm _).trans (hb.sum ha hh hL hX hF)
  have h₃ : |∑ v, (T F-b v)| ≤ (h : ℝ)^dK * ε := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun v _ => h₁ v)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc]
  apply le_of_mul_le_mul_left _ (show 0 < (h : ℝ)^dK by positivity)
  change (h : ℝ)^dK * |T F| ≤ _
  rw [mul_add,show (h : ℝ)^dK * |T F| = |(h : ℝ)^dK * T F| by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (h : ℝ)^dK)]]
  have he : (h : ℝ)^dK * T F = ∑ v, (T F-b v) + ∑ v, b v := by
    rw [Finset.sum_sub_distrib,sub_add_cancel,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc]
  change |(h : ℝ)^dK * T F| ≤ _
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add h₃ h₂)

end SarnakK.PrimeTransfer
