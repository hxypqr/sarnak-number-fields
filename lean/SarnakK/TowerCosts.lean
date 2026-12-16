module

public import SarnakK.HeckeBridgeRealBounds

/-!
# Elementary operations on the quantitative height bounds
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {x y : ℕ → ℝ} {f g : ℕ → ℕ}

theorem TowerBound.real (hf : TowerBound f) : RealTowerBound (fun i => (f i:ℝ)) :=
  ⟨f,hf,fun _ => le_rfl⟩

theorem RealTowerBound.ceil (hx : RealTowerBound x) : TowerBound (fun i => ⌈x i⌉₊) := by
  obtain ⟨f,hf,h⟩ := hx
  exact hf.mono fun i => Nat.ceil_le.mpr (h i)

theorem TowerBound.variable_pow (hf : TowerBound f) (hg : TowerBound g) :
    TowerBound (fun i => (f i)^(g i)) := by
  apply (hf.mul hg).exp.mono
  intro i
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem RealTowerBound.variable_pow (hx : RealTowerBound x) (hn : ∀ i, 0 ≤ x i)
    (hg : TowerBound g) : RealTowerBound (fun i => (x i)^(g i)) := by
  obtain ⟨f,hf,h⟩ := hx
  refine (hf.variable_pow hg).real.mono fun i => ?_
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (hn i) (h i) _

theorem RealTowerBound.maximum (hx : RealTowerBound x) (hy : RealTowerBound y) :
    RealTowerBound (fun i => max (x i) (y i)) := by
  obtain ⟨f,hf,h⟩ := hx
  obtain ⟨g,hg,k⟩ := hy
  refine (hf.maximum hg).real.mono fun i => ?_
  rw [Nat.cast_max]
  exact max_le_max (h i) (k i)

theorem RealTowerBound.div (hx : RealTowerBound x) (hy : RealTowerBound (fun i => (y i)⁻¹))
    (hy₀ : ∀ i, 0 ≤ y i) : RealTowerBound (fun i => x i / y i) := by
  simpa only [div_eq_mul_inv] using hx.mul hy (fun i => inv_nonneg.mpr (hy₀ i))

theorem RealTowerBound.inv_min (hx : RealTowerBound (fun i => (x i)⁻¹))
    (hy : RealTowerBound (fun i => (y i)⁻¹)) : RealTowerBound (fun i => (min (x i) (y i))⁻¹) := by
  apply (hx.maximum hy).mono
  intro i
  rcases le_total (x i) (y i) with h | h
  · rw [min_eq_left h]
    exact le_max_left _ _
  · rw [min_eq_right h]
    exact le_max_right _ _

end SarnakK.Hecke
