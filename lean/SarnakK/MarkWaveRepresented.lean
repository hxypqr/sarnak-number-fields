module

public import SarnakK.MarkWaveTranslation
public import SarnakK.MarkWaveMetric

/-!
# Translation bounds for products, phases, and witness tuples
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Hecke Lifting
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X Y : PolynomialSpace e} {u v r s D n m : ℕ}

namespace CompactGauge.Translates

theorem product {a : CompactGauge X u} {b : CompactGauge Y u}
    (ha : a.Translates m) (hb : b.Translates m) :
    (a.product b).Translates m := by
  refine ⟨fun x => max_le (ha.bounded _) (hb.bounded _),?_⟩
  intro x y hx
  have h₁ : ‖X.coord x.1‖ ≤ 1 := by
    refine le_trans ?_ hx
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    exact fun i => norm_le_pi_norm ((X.product Y).coord x) (.inl i)
  have h₂ : ‖Y.coord x.2‖ ≤ 1 := by
    refine le_trans ?_ hx
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    exact fun i => norm_le_pi_norm ((X.product Y).coord x) (.inr i)
  exact max_le ((ha.conjugate _ _ h₁).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)))
    ((hb.conjugate _ _ h₂).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)))

theorem tuple {Z : Fin n → GroupPath e} {a : ∀ i, SignalGauge (Z i).toGroupSignal u}
    (ha : ∀ i, (a i).toCompactGauge.Translates m) (hn : 0 < n) :
    (SignalGauge.tuple (V := Z) a hn).toCompactGauge.Translates m := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨fun x => ciSup_le (fun i => (ha i).bounded _),?_⟩
  intro x y hx
  apply ciSup_le
  intro i
  have h₁ : ‖(Z i).space.coord (x i)‖ ≤ 1 := by
    refine le_trans ?_ hx
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    exact fun j => norm_le_pi_norm ((GroupPath.tuple Z hn).space.coord x) ⟨i,j⟩
  exact ((ha i).conjugate (x i) (y i) h₁).trans (mul_le_mul_of_nonneg_left
    (le_ciSup (f := fun j => (a j).size (y j)) (Set.finite_range _).bddAbove i) (Nat.cast_nonneg _))

theorem uniform (e : Coordinates K) {b : Letter} {M : Realization b.data}
    (h : NilSize M u D) (hs : NilSize M s v) (hr : b.data.dim ≤ r) (hL : 1 ≤ b.data.L) :
    (SignalGauge.of_size e (b := b) h).toCompactGauge.Translates (conjugateCost r s v) :=
  ⟨(realized e (b := b) hs hr hL).bounded,(realized e (b := b) hs hr hL).conjugate⟩

end CompactGauge.Translates

namespace Witness

variable {U : Finset Letter} {M : ∀ b ∈ U, Realization b.data}

theorem gauge_translates (h : ∀ b hb, NilSize (M b hb) u D)
    (hs : ∀ b hb, NilSize (M b hb) s v)
    (hr : ∀ b ∈ U, b.data.dim ≤ r) (hL : ∀ b ∈ U, 1 ≤ b.data.L) (z : Witness e U) :
    (z.gauge h).toCompactGauge.Translates (conjugateCost r s v) := by
  obtain ⟨t,a,ha,x,hx⟩ := z
  cases t with
  | none =>
    refine ⟨fun _ => zero_le_one,fun _ _ _ => ?_⟩
    change (0:ℝ) ≤ _ * 0
    simp
  | some i =>
    exact CompactGauge.Translates.uniform e (b := i.val) (h i.val i.property)
      (hs i.val i.property) (hr _ i.property) (hL _ i.property)

theorem product_translates (h : ∀ b hb, NilSize (M b hb) u D)
    (hs : ∀ b hb, NilSize (M b hb) s v)
    (hr : ∀ b ∈ U, b.data.dim ≤ r) (hL : ∀ b ∈ U, 1 ≤ b.data.L)
    (z : Fin n → Witness e U) (hn : 0 < n) :
    (productGauge h z hn).toCompactGauge.Translates (conjugateCost r s v) :=
  CompactGauge.Translates.tuple (Z := fun i => asGroupPath M (z i))
    (a := fun i => (z i).gauge h) (fun i => (z i).gauge_translates h hs hr hL) hn

end Witness
end SarnakK.PrimeTransfer.MarkWave
