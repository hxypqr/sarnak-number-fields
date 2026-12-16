module

public import SarnakK.RaisingBridgeSlideSum
public import SarnakK.RaisingBridgeShift

/-!
# Transferring local marked estimates across a small perturbation

The set of sliding centres is enlarged once. For each displacement
the corresponding sum of the absolute errors is bounded by a single
annular first moment, independent of all choices of local words.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {f g : 𝓞 K → ℂ}
    {h k : ℕ} {L X Y ε θ : ℝ}

theorem annulus_neg {x : 𝓞 K} (hx : x ∈ annulus K L X) : -x ∈ annulus K L X := by
  refine mem_annulus.mpr fun φ => ?_
  simpa only [map_neg,norm_neg] using mem_annulus.mp hx φ

theorem slide_inside (e : Coordinates K) (hL : 1 < L) :
    ∀ᶠ Y : ℝ in atTop, ∀ h : ℕ, 0 < h → ∀ z ∈ annulus K L (h*Y),
      ∀ v ∈ cube e h, z+v ∈ annulus K (2*L) (h*Y) := by
  filter_upwards [sliding_variation e hL zero_lt_one] with Y hy
  intro h hh z hz v hv
  simpa only [neg_sub,sub_neg_eq_add,add_comm] using
    annulus_neg (hy h hh (-z) (annulus_neg hz) v hv).1

theorem shifted_error (hL : 0 < L) (hX : 0 < X)
    (hs : ∀ z ∈ annulus K L X, ∀ v ∈ cube e h, z+v ∈ annulus K (2*L) X)
    (he : ∑ x ∈ annulus K (2*L) X, ‖f x-g x‖ / ‖normN x‖ ≤ θ) :
    ∑ z ∈ annulus K L X, ∑ v : ↥(cube e h), ‖f (z+v.val)-g (z+v.val)‖ ≤
      θ * ((2*L)*X)^dK * h^dK := by
  let T := annulus K (2*L) X
  let R := 2*L*X
  have hr : 0 < R := by unfold R; positivity
  have hall : ∑ x ∈ T, ‖f x-g x‖ ≤ θ * R^dK := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx => ?_
    have hm : 0 < ‖normN x‖ ∧ ‖normN x‖ ≤ R^dK := by
      rw [normN,Complex.norm_natCast]
      obtain ⟨hl,hu⟩ := annular_mass (by positivity) hX hx
      exact ⟨lt_of_lt_of_le (by positivity) hl,hu⟩
    rw [div_mul_eq_mul_div,le_div_iff₀ hm.1]
    exact mul_le_mul_of_nonneg_left hm.2 (norm_nonneg _)
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : ↥(cube e h), θ * R^dK := by
      refine Finset.sum_le_sum fun v _ => le_trans ?_ hall
      have hsub : (annulus K L X).image (·+v.val) ⊆ T := by
        intro x hx
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
        exact hs z hz _ v.property
      have hm := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => ‖f x-g x‖)
        hsub (fun _ _ _ => norm_nonneg _)
      rw [Finset.sum_image (add_left_injective _).injOn] at hm
      exact hm
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,card_cube,nsmul_eq_mul,
        Nat.cast_pow,mul_comm]

set_option maxHeartbeats 1100000 in
theorem SlideBound.perturb (hg : SlideBound e S k g L X h ε)
    (hu : ∀ a ∈ S, ∀ x, ‖a x‖ ≤ 1) (hL : 0 < L) (hX : 0 < X)
    (hs : ∀ z ∈ annulus K L X, ∀ v ∈ cube e h, z+v ∈ annulus K (2*L) X)
    (he : ∑ x ∈ annulus K (2*L) X, ‖f x-g x‖ / ‖normN x‖ ≤ θ) :
    SlideBound e S k f L X h (ε + θ*(2*L)^dK) := by
  obtain ⟨b,hb,hb'⟩ := hg
  let E (z : 𝓞 K) := ∑ v : ↥(cube e h), ‖f (z+v.val)-g (z+v.val)‖
  refine ⟨fun z => b z + E z,?_,?_⟩
  · intro z hz
    refine ⟨add_nonneg (hb z hz).1 (Finset.sum_nonneg (fun _ _ => norm_nonneg _)),?_⟩
    intro w hw
    refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add ((hb z hz).2 w hw) ?_)
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [← sub_mul,norm_mul,norm_sub_rev]
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact cutWords_unit hu _ hw v
  rw [Finset.sum_add_distrib]
  exact (add_le_add hb' (shifted_error hL hX hs he)).trans_eq (by rw [mul_pow (2*L)]; ring)

theorem SlideBound.increase (hg : SlideBound e S k g L X h ε)
    (hX : 0 ≤ X) (hle : ε ≤ θ) : SlideBound e S k g L X h θ := by
  obtain ⟨b,hb,hb'⟩ := hg
  exact ⟨b,hb,hb'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity))⟩

end SarnakK.PrimeTransfer
