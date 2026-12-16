module

public import SarnakK.MarkWaveClipMetric
public import SarnakK.MarkWaveProductFlag

/-!
# Cartesian products of coordinate gauges with integral lattices
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Hecke Lifting
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X Y : PolynomialSpace e} {u v s D m : ℕ}

namespace CompactGauge

structure Model (a : CompactGauge X u) (s D : ℕ) : Prop where
  law : CoordinateLaws s D X.coord
  integral : ∀ x, x ∈ X.lattice ↔ ∀ i, ∃ n : ℤ, X.coord x i = n
  bounded : ∀ x, a.size x ≤ 1
  local_norm : ∀ x, a.size x < 1 → ∀ i, ‖X.coord x i‖ ≤ a.size x

namespace Model

variable {a : CompactGauge X u} {b : CompactGauge Y u}

theorem lower (h : a.Model s D) (x : X.G) : min 1 ‖X.coord x‖ ≤ a.size x := by
  by_cases h₁ : a.size x < 1
  · exact (min_le_right _ _).trans ((pi_norm_le_iff_of_nonneg (a.nonneg _)).mpr (h.local_norm x h₁))
  exact (min_le_left _ _).trans (le_of_not_gt h₁)

theorem upper (h : a.Model s D) (hu : 0 < u) (x : X.G) :
    let _ := a.toGauge.metric
    dist 1 x ≤ u * ‖X.coord x‖ := by
  intro _
  rw [dist_comm]
  refine (a.toGauge.delta_le _ _).trans ?_
  rw [inv_one,mul_one]
  by_cases hx : ‖X.coord x‖ ≤ 1
  · have hh := a.small x 1 hx (by rw [h.law.zero,norm_zero]; exact zero_le_one)
    rw [inv_one,mul_one,h.law.zero,sub_zero] at hh
    exact hh
  exact (h.bounded _).trans (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hu)
    (le_of_not_ge hx))

theorem product (ha : a.Model s D) (hb : b.Model s D) (hD : 0 < D) :
    (a.product b).Model s D := by
  refine ⟨⟨?_,?_⟩,?_,fun x => max_le (ha.bounded _) (hb.bounded _),?_⟩
  · funext i
    rcases i with i|i
    · exact congrFun ha.law.zero i
    exact congrFun hb.law.zero i
  · rintro (i|j)
    · exact ha.law.factor hD (MonoidHom.fst X.G Y.G) Sum.inl_injective (fun _ _ => rfl) i
    exact hb.law.factor hD (MonoidHom.snd X.G Y.G) Sum.inr_injective (fun _ _ => rfl) j
  · intro x
    constructor
    · rintro ⟨hl,hr⟩ (i|j)
      · exact (ha.integral _).mp hl i
      exact (hb.integral _).mp hr j
    intro h
    exact ⟨(ha.integral _).mpr (fun i => h (.inl i)),(hb.integral _).mpr (fun j => h (.inr j))⟩
  intro x hx
  obtain ⟨hl,hr⟩ := max_lt_iff.mp hx
  rintro (i|j)
  · exact (ha.local_norm x.1 hl i).trans (le_max_left _ _)
  exact (hb.local_norm x.2 hr j).trans (le_max_right _ _)

theorem tuple {Z : Fin m → GroupPath e} {g : ∀ i, SignalGauge (Z i).toGroupSignal u}
    (h : ∀ i, (g i).toCompactGauge.Model s D) (hm : 0 < m) (hD : 0 < D) :
    (SignalGauge.tuple (V := Z) g hm).toCompactGauge.Model s D := by
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  refine ⟨⟨?_,?_⟩,?_,fun x => ciSup_le (fun i => (h i).bounded _),?_⟩
  · funext i
    exact congrFun (h i.1).law.zero i.2
  · rintro ⟨i,j⟩
    let π : (∀ l, (Z l).space.G) →* (Z i).space.G :=
      { toFun := fun x => x i, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have hi : Function.Injective (Sigma.mk (β := fun l => (Z l).space.I) i) := by
      intro l r he
      simpa using he
    exact (h i).law.factor hD π hi (fun _ _ => rfl) j
  · intro x
    constructor
    · intro hx j
      exact ((h j.1).integral _).mp (hx j.1 (Set.mem_univ _)) j.2
    intro hx j _
    exact ((h j).integral _).mpr (fun i => hx ⟨j,i⟩)
  intro x hx i
  have ht := le_ciSup (f := fun j => (g j).size (x j)) (Set.finite_range _).bddAbove i.1
  exact ((h i.1).local_norm _ (ht.trans_lt hx) i.2).trans ht

end Model
end CompactGauge
end SarnakK.PrimeTransfer.MarkWave
