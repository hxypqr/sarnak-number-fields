module

public import SarnakK.TowerParameters
public import SarnakK.RaisingBridgeTopRate

/-!
# Growth of the two terminal tolerances
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

open Amplification
variable {K : Type} [Field K] [NumberField K]
    {J : ℕ} {B R : ℝ} {η : ℕ → ℝ}

variable {x y : ℕ → ℝ}

theorem RealTowerBound.inv_product (hx : RealTowerBound (fun m => (x m)⁻¹))
    (hy : RealTowerBound (fun m => (y m)⁻¹)) (hy₀ : ∀ m, 0 ≤ y m) :
    RealTowerBound (fun m => (x m * y m)⁻¹) := by
  simpa only [mul_inv] using hx.mul hy (fun m => inv_nonneg.mpr (hy₀ m))

theorem RealTowerBound.inv_quotient (hx : RealTowerBound (fun m => (x m)⁻¹))
    (hy : RealTowerBound y) (hy₀ : ∀ m, 0 ≤ y m) :
    RealTowerBound (fun m => (x m / y m)⁻¹) := by
  simpa only [div_eq_mul_inv,mul_inv,inv_inv] using hx.mul hy hy₀

theorem RealTowerBound.inv_power (hx : RealTowerBound (fun m => (x m)⁻¹))
    (hx₀ : ∀ m, 0 ≤ x m) (d : ℕ) : RealTowerBound (fun m => (x m ^ d)⁻¹) := by
  simpa only [inv_pow] using hx.pow (fun m => inv_nonneg.mpr (hx₀ m)) d

variable {d : ∀ m, Parameters J B R (η m)} {C G : ℕ → ℝ}

theorem ControlledParameters.height (h : ControlledParameters d) :
    TowerBound (fun m => 2*((d m).N+J)) :=
  (TowerBound.const 2).mul (h.depth.add (.const J))

theorem ControlledParameters.cuts (h : ControlledParameters d)
    (K : Type) [Field K] [NumberField K] {k : ℕ → ℕ} (hk : TowerBound k) :
    TowerBound (fun m => towerCuts K (k m) (2*((d m).N+J))) :=
  hk.add (h.height.mul (.const _))

theorem ControlledParameters.square (h : ControlledParameters d) :
    RealTowerBound (fun m => ((d m).δ^2)⁻¹) :=
  h.precision.inv_power (fun m => (d m).δ_pos.le) 2

theorem ControlledParameters.budget (h : ControlledParameters d)
    (hC : RealTowerBound C) (hp : ∀ m, 0 ≤ C m) :
    RealTowerBound (fun m => waveBudget (C m) ((d m).δ^2) R⁻¹ (d m).N) := by
  have hu := (RealTowerBound.const 1).add (hC.pow hp 2)
  have hv := h.square.inv_quotient (.const 3) (fun _ => by norm_num)
  have hw := (hu.div hv (fun i => by positivity)).variable_pow (fun i => by positivity) h.depth
  exact (RealTowerBound.const R⁻¹).mul hw (fun i => by positivity)

theorem ControlledParameters.atom (h : ControlledParameters d) (hR : 0 < R)
    (hC : RealTowerBound C) (hp : ∀ m, 0 ≤ C m) :
    RealTowerBound (fun m => (atomCutoff (d m) (C m))⁻¹) := by
  have hu := h.square.inv_half.inv_power (fun i => by positivity) J
  have hv := (RealTowerBound.const B⁻¹).inv_product hu (fun i => by positivity)
  exact (hv.inv_quotient (h.budget hC hp) (fun i => by unfold waveBudget; positivity)).inv_half

theorem ControlledParameters.lift (h : ControlledParameters d)
    (hG : RealTowerBound G) (hp : ∀ m, 0 ≤ G m) :
    RealTowerBound (fun m => (liftCutoff (d m) (G m))⁻¹) := by
  have hu := (h.time.inv_product h.square (fun _ => by positivity)).inv_quotient
    (.const 100) (fun _ => by norm_num)
  have hv := hu.inv_power (fun i => by have := (d i).t_pos; positivity) 2
  have hw := (RealTowerBound.const 20).mul (hG.add (.const 1)) (fun i => by have := hp i; positivity)
  exact (RealTowerBound.const (1:ℝ)⁻¹).inv_min
    (hv.inv_quotient hw (fun i => by have := hp i; positivity))

end SarnakK.Hecke
