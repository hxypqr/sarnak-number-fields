module

public import SarnakK.CharBridgeRecSizes

/-! # Scalar recurrence for homogeneous forms on prime labels -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Transport
open NumberField Filter Interpolation Malcev Hecke OrdinaryLaw
open scoped Classical BigOperators

namespace Recurrence
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

open PrimeClasses

/-- For a fixed field and coordinate lattice, only the full cube moment
bounds from the linear-forms theorem are needed. The chosen prime family
may be arbitrarily sparse. -/
theorem scalar_of_quantitative (hk : QuantitativeKai e) (A : BallSupply K) (s : ℕ) :
    ScalarRecurrence A e s := by
  obtain ⟨c,C,hc,hC,h⟩ := direction_supply hk A s
  obtain ⟨r,hr⟩ := eventually_atTop.mp h
  intro u hu hp
  let Q := fun n => common K c C s (u n)
  have hQ (n : ℕ) : 0 < Q n := by
    have := hp n
    unfold Q common multiplicity
    positivity
  obtain ⟨ht,hy⟩ := tower_sizes hu e c C s
  refine ⟨fun n => max r (start s (Q n) (u n)),fun n => allowance e s (Q n) (u n),
    (TowerBound.const _).maximum ht,hy,?_⟩
  intro n i hi P ξ a h hP hh T W q hT hTu hWu hq hqu j hj hs f hf E hE he
  let F := E.image Subtype.val
  have hcF : F.card = E.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hfA : F ⊆ A.T (2^i) := by
    intro x hx
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hx
    exact hP.1 d.property
  have hv := hr i (le_trans (le_max_left _ _) hi) hfA hT hTu
    (by rwa [hcF]) j hj hs
  have hyF (x) (hx : x ∈ F) : ∃ y, Denom q y ∧ (h:ℝ)^j * |f x - y| ≤ W := by
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    exact he d hd
  have hR : 2^i ≤ c*2^i := Nat.le_mul_of_pos_left _ hc
  obtain ⟨ha,hb,hd,hw⟩ := valid_sizes (e := e) (hQ n) hqu hWu hj hs hh
    (le_trans (le_max_right _ _) hi)
  have ht' : 2^dK * 2^j * multiplicity K c C s (u n) ≤ Q n :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs))
  obtain ⟨g,hg,hg',hx⟩ := recover (s := s) (hQ n) (ha.trans hR) hq hh.pos hb ht' hv hf hyF
  refine ⟨g,hg,fun x => (hg' x).enlarge (Nat.dvd_factorial ?_ hd),?_⟩
  · unfold denominator
    have := hQ n
    positivity
  intro x hxs
  refine le_trans ?_ ((hx x hxs).trans (Nat.cast_le.mpr hw))
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hR) (Nat.cast_nonneg h)) _) (abs_nonneg _)

end Recurrence

/-- Scalar recurrence on prime labels, including the dyadic layer and
the arbitrarily long higher-layer ranges. -/
theorem scalar_recurrence {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    (hk : PrimeClasses.KaiLinear e) (A : BallSupply K) (s : ℕ) :
    ScalarRecurrence A e s :=
  Recurrence.scalar_of_quantitative hk.quantitative A s

end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport