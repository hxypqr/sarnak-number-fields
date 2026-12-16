module

public import SarnakK.SeparatedTests
public import SarnakK.RaisingBridgeSlideSum

/-!
# Selection on translated cubes

A near maximizer exists for every centre without a compactness
assumption on the tests. Summing over fibres modulo a large integer
keeps the actual weighted sums, even when a few centres have
exceptionally large mass.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open OrdinaryLaw

theorem position_spacing (e : Coordinates K) {m : ℕ} (r : 𝓞 K)
    (Z : Finset (𝓞 K)) :
    SeparatedCentres (Z.filter fun z => position e m z = r) m := by
  intro x hx y hy hxy
  have he := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  let a := address e m x - address e m y
  have hd : x - y = (m : 𝓞 K) * a := by
    rw [← nsmul_eq_mul]
    unfold a
    rw [smul_sub]
    unfold position at he
    linear_combination he
  by_contra! hs
  have hz : a = 0 := by
    apply integral_eq_zero_of_small_conjugates
    intro φ
    have hlt := hs φ
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,← map_sub,← map_sub,
      hd,map_mul,map_natCast,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at hlt
    exact lt_of_mul_lt_mul_left (by simpa only [mul_one] using hlt :
      (m:ℝ) * ‖φ (a : K)‖ < (m:ℝ) * 1) (by positivity)
  exact hxy (sub_eq_zero.mp (by rw [hd,hz,mul_zero]))

theorem sum_by_spacing (e : Coordinates K) {m : ℕ} (hm : 0 < m)
    {Z : Finset (𝓞 K)} {f : 𝓞 K → ℝ} {B : ℝ}
    (h : ∀ X ⊆ Z, SeparatedCentres X m → ∑ z ∈ X, f z ≤ B) :
    ∑ z ∈ Z, f z ≤ (m : ℝ)^dK * B := by
  have ht : ∀ x ∈ Z, position e m x ∈ cube e m := fun x _ => tile_position e hm x
  rw [← Finset.sum_fiberwise_of_maps_to ht]
  calc
    _ ≤ ∑ _r ∈ cube e m, B := Finset.sum_le_sum fun r _ =>
      h _ (Finset.filter_subset _ _) (position_spacing e r Z)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,card_cube,Nat.cast_pow]

theorem select_half_word {V : Type} [Fintype V] {U : Set (V → ℂ)}
    (hne : U.Nonempty) (hu : ∀ w ∈ U, ∀ v, ‖w v‖ ≤ 1) (f : V → ℂ) :
    ∃ a ∈ U, ∀ w ∈ U, ‖∑ v, f v * w v‖ ≤ 2 * ‖∑ v, f v * a v‖ := by
  let g (w : V → ℂ) := ‖∑ v, f v * w v‖
  let R := g '' U
  have hb : BddAbove R := by
    refine ⟨∑ v, ‖f v‖,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hu _ hw _)
  have hs (w) (hw : w ∈ U) : g w ≤ sSup R := le_csSup hb ⟨w,hw,rfl⟩
  by_cases hp : 0 < sSup R
  · obtain ⟨_,⟨a,ha,rfl⟩,ht⟩ := exists_lt_of_lt_csSup (hne.image g) (half_lt_self hp)
    exact ⟨a,ha,fun w hw => (hs w hw).trans (by linarith only [ht])⟩
  obtain ⟨a,ha⟩ := hne
  exact ⟨a,ha,fun w hw => (hs w hw).trans ((le_of_not_gt hp).trans (by positivity))⟩

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {k H : ℕ}

theorem CutModel.some_word (model : CutModel e S) : (cutWords e S k H).Nonempty := by
  obtain ⟨f,hf,_⟩ := model.active
  refine ⟨fun v => f v.val,f,⟨f,hf,fun _ => (0,0),?_⟩,fun _ => rfl⟩
  intro x
  simp [cutAt]

theorem CutModel.slide_of_spaced (model : CutModel e S) {h c : ℕ}
    (hh : 0 < h) (hc : 0 < c) {L X ε : ℝ} {f : 𝓞 K → ℂ}
    (hbound : ∀ Z ⊆ annulus K L X, SeparatedCentres Z (c*h) →
      ∀ w : ↥Z → ↥(cube e h) → ℂ, (∀ z, w z ∈ cutWords e S k h) →
        (∑ z : ↥Z, ‖∑ v : ↥(cube e h), f (z.val+v.val) * w z v‖) ≤
          (ε/2)/(c:ℝ)^dK * X^dK) :
    SlideBound e S k f L X h ε := by
  choose a ha hb using fun z : 𝓞 K => select_half_word
    (model.some_word (k := k) (H := h)) (cutWords_unit model.unit)
    (fun v => f (z+v.val))
  let b (z : 𝓞 K) := ‖∑ v : ↥(cube e h), f (z+v.val) * a z v‖
  refine ⟨fun z => 2*b z,fun z _ => ⟨by unfold b; positivity,hb z⟩,?_⟩
  have ht (Z) (hz : Z ⊆ annulus K L X) (hs : SeparatedCentres Z (c*h)) :
      ∑ z ∈ Z, b z ≤ (ε/2)/(c:ℝ)^dK * X^dK := by
    rw [← Finset.sum_attach]
    exact hbound Z hz hs (fun z => a z.val) (fun z => ha z.val)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_by_spacing e (Nat.mul_pos hc hh) ht)
    (zero_le_two : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [Nat.cast_mul,mul_pow]
  field_simp

end SarnakK.PrimeTransfer
