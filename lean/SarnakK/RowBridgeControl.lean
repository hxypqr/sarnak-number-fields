module

public import SarnakK.RowBridgeShape

/-!
# Comparing multiplication by two tuples of nearby generators
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField
open scoped Classical BigOperators

open Metric PrimeTransfer
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "E" => (Fin (Module.finrank ℚ K) → ℝ)

def MultiplierControl (e : Coordinates K) (d p : 𝓞 K) (δ : ℝ) : Prop :=
  ∀ x : E, ‖timeMul e p x‖ ≤ δ * ‖timeMul e d x‖

variable {a b d p : 𝓞 K} {δ γ : ℝ}

theorem timeMul_commute (e : Coordinates K) (a b : 𝓞 K) (x : E) :
    timeMul e a (timeMul e b x) = timeMul e b (timeMul e a x) := by
  rw [← timeMul_mul,mul_comm,timeMul_mul]

theorem MultiplierControl.mul (h : MultiplierControl e d p δ)
    (g : MultiplierControl e a b γ) (hd : 0 ≤ δ) :
    MultiplierControl e (d*a) (p*b) (δ*γ) := by
  intro x
  rw [timeMul_mul,timeMul_mul,mul_assoc]
  refine (h _).trans (mul_le_mul_of_nonneg_left ?_ hd)
  rw [timeMul_commute e d b,timeMul_commute e d a]
  exact g _

theorem MultiplierControl.prod {ι : Type} [Fintype ι] {a b : ι → 𝓞 K} {c : ι → ℝ}
    (h : ∀ i, MultiplierControl e (a i) (b i) (c i)) (hc : ∀ i, 0 ≤ c i) :
    MultiplierControl e (∏ i, a i) (∏ i, b i) (∏ i, c i) := by
  suffices ∀ s : Finset ι, MultiplierControl e (∏ i ∈ s, a i) (∏ i ∈ s, b i)
      (∏ i ∈ s, c i) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => intro x; simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i).mul ih (hc i)

theorem MultiplierControl.scale (h : MultiplierControl e d p δ) (a : 𝓞 K) :
    MultiplierControl e (a*d) (a*p) δ := by
  intro x
  rw [mul_comm a p,mul_comm a d,timeMul_mul,timeMul_mul]
  exact h _

theorem MultiplierControl.pull (h : MultiplierControl e d p δ) (hd : d ≠ 0)
    {x y : E} (he : timeMul e d x = timeMul e p y) :
    ‖x‖ ≤ δ * ‖y‖ := by
  obtain ⟨z,hz⟩ := (timeMulEquiv e hd).surjective y
  change timeMul e d z = y at hz
  obtain rfl := hz
  have hx : x = timeMul e p z :=
    timeMul_injective e hd (he.trans (timeMul_commute _ _ _ _))
  rw [hx]
  exact h _

theorem MultiplierControl.inside (h : MultiplierControl e d p δ) (hd : d ≠ 0)
    {r s : ℝ} (hδ : 0 ≤ δ) (hr : δ*s ≤ r) (a : 𝓞 K) :
    (timeMul e d) ⁻¹' (timeMul e (a*p) '' closedBall (0 : E) s) ⊆
      timeMul e a '' closedBall (0 : E) r := by
  rintro y ⟨t,ht,hyt⟩
  obtain ⟨x,hx⟩ := (timeMulEquiv e hd).surjective (timeMul e p t)
  change timeMul e d x = timeMul e p t at hx
  refine ⟨x,?_,timeMul_injective e hd ?_⟩
  · rw [mem_closedBall,dist_zero_right] at ht ⊢
    exact (h.pull hd hx).trans ((mul_le_mul_of_nonneg_left ht hδ).trans hr)
  · rw [timeMul_commute,hx,← timeMul_mul]
    exact hyt

end SarnakK.OrdinaryLaw
