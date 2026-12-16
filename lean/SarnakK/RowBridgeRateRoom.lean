module

public import SarnakK.RowBridgeRatePower
public import SarnakK.LawEntropyLogRange
public import SarnakK.LawEntropyBlock

/-!
# The two dictionary budgets with the actual height and common slow parameter
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

open Hecke Seed EntropyGrid EntropyScale Topology
variable {K : Type} [Field K] [NumberField K] {A : BallSupply K}
    {C L : ℕ} {P : Source A} {G : Mesh K C L} {u : ℝ}

theorem row_height_log (B : Chain P G u)
    (hb : Real.log (base K : ℝ) ≤ u)
    (hs : Real.log (B.start (early u * width u)) ≤ 6*u) :
    Real.log (B.height (early u):ℝ) ≤ Real.exp (7*u) := by
  have hb' : Real.log (base K : ℝ) ≤ Real.exp u :=
    hb.trans (by linarith only [Real.add_one_le_exp u])
  let i := early u * width u
  have hp : 0 < (B.start i:ℝ) := Nat.cast_pos.mpr (B.start_pos _)
  have h : ((B.start i / 4:ℕ):ℝ) ≤ Real.exp (6*u) :=
    (Nat.cast_le.mpr (Nat.div_le_self _ 4)).trans ((Real.log_le_iff_le_exp hp).mp hs)
  rw [Chain.height,Nat.cast_pow,Real.log_pow]
  calc
    _ ≤ Real.exp (6*u) * Real.exp u := (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem row_rate_room (P : Source A) (ξ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {C L : ℕ} {G : Mesh K C L}, ∀ B : Chain P G n,
      B.first = initial n → ∀ M g : ℝ, (n:ℝ) ≤ g →
      ξ * slow n ^ 6 ≤ Real.exp ((B.plan M g).g (early n)) ∧
      ξ * slow n ^ 3 * (B.height (early n):ℝ)^6 ≤ Real.exp ((B.plan M g).g (depth n)) := by
  filter_upwards [ranges_small P,tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (10:ℝ)),tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ξ),tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (Real.log (base K:ℝ))),tendsto_natCast_atTop_atTop.eventually
      (power_exp 1 18)] with n hr hn hξ hb hp
  intro C L G B hB M g hg
  rw [one_mul] at hp
  have hs := (hr B hB).1 (early n * width n) le_rfl
  exact ⟨row_charge_prefix hn hξ hg,
    row_charge_suffix hn hξ hg hp ((scale_pos K _).trans_le (B.height_lower _))
      (row_height_log B hb hs)⟩

end SarnakK.OrdinaryLaw
