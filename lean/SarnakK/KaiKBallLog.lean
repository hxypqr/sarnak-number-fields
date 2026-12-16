module

public import SarnakK.KaiKBallWindow
public import SarnakK.RowSignBallSupply

/-!
# Uniform prime-element ball counts from a full-box Gowers estimate

A single fixed basis in the Gowers hypothesis works for every radius.
The only archimedean dependence in removing prime powers is the finite
bound on the number of unit associates for radii bounded away from one.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators
open OrdinaryLaw Frequency Metric

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

open Hecke

theorem proper_decay {A : ℝ} (ha : 0 ≤ A) (m : ℕ) :
    ∀ᶠ X : ℝ in atTop,
      m * (A * Real.sqrt X * (Real.log X / Real.log 2 + 1)) * Real.log X ≤
        X / Real.log X := by
  let C := m*A*((Real.log 2)⁻¹+1)
  have hs := ((isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ)
    (by norm_num : (0:ℝ)<1/2)).const_mul_left C).eventuallyLE
  filter_upwards [hs,Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0:ℝ)] with X hx hL hX
  rw [Real.norm_eq_abs,Real.norm_eq_abs,← Real.sqrt_eq_rpow,Real.rpow_natCast,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hx
  have h := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hx) (Real.sqrt_nonneg X)
  rw [Real.mul_self_sqrt hX.le] at h
  have h₀ : 0 < Real.log X := zero_lt_one.trans_le hL
  have h₁ : Real.log X / Real.log 2 + 1 ≤ ((Real.log 2)⁻¹+1) * Real.log X := by
    rw [add_mul,one_mul,mul_comm,← div_eq_mul_inv]
    linarith
  rw [le_div_iff₀ h₀]
  calc
    _ ≤ m * (A * Real.sqrt X * (((Real.log 2)⁻¹+1) * Real.log X)) *
        Real.log X * Real.log X := by gcongr
    _ = C * Real.log X ^ 3 * Real.sqrt X := by unfold C; ring
    _ ≤ _ := h

theorem CramerSaving.ball_log {e : Coordinates K} (h : CramerSaving e) :
    UniformBallLog K := by
  obtain ⟨B⟩ := BallSieve.frame_exists e
  obtain ⟨C,hC,hs⟩ := B.raw_ball_log h
  obtain ⟨R,hR,hN⟩ := ballNormBound K
  obtain ⟨A,hA,hI⟩ := prefix_ideal_count K
  refine ⟨B.coeff,B.coeff_pos,?_⟩
  intro r₀ hr₀
  obtain ⟨m,hm⟩ := ballFibreBound e hr₀
  have ht : Tendsto (fun n : ℕ => R * (n:ℝ)^dK) atTop atTop :=
    by
      refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop (R:=ℝ))
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (le_self_pow₀ (by exact_mod_cast hn : (1:ℝ) ≤ n)
        (Module.finrank_pos (R:=ℚ) (M:=K)).ne').trans
        (le_mul_of_one_le_left (by positivity) hR)
  refine ⟨R+C,by positivity,?_⟩
  filter_upwards [hs,ht.eventually (proper_decay (zero_le_one.trans hA) m),
    eventually_gt_atTop 1] with n hΛ hp hn r hr hr' T hT
  have hn' : 0 < n := by omega
  have hn₁ : (1:ℝ) < n := by exact_mod_cast hn
  have hr₁ : r ≤ 1 := hr'.trans hr₀.le
  let X := R * (n:ℝ)^dK
  have hx : (n:ℝ) ≤ X :=
    (le_self_pow₀ hn₁.le (Module.finrank_pos (R:=ℚ) (M:=K)).ne').trans
      (le_mul_of_one_le_left (by positivity) hR)
  have hD (x) := B.mem_arch hn' (show r ≤ 3 by linarith) x
  have he := proper_power_cost hI (hn₁.le.trans hx) (B.points n r)
    (fun x hd => hN n hn' hr₁ x ((hD x).mp hd)) m
    (hm hr' _ (fun x hd => (hD x).mp hd))
  have ht₁ : (B.points n r).filter (fun x => Prime (Ideal.span {x})) = T n := by
    ext x
    rw [Finset.mem_filter,hD,hT]
    exact ⟨fun a => ⟨hn',a.2,a.1⟩,fun a => ⟨a.2.2,a.2.1⟩⟩
  rw [ht₁,abs_sub_comm] at he
  have hdec := (he.trans hp).trans (div_le_div_of_nonneg_left
    ((zero_le_one.trans hn₁.le).trans hx) (Real.log_pos hn₁)
    (Real.log_le_log (by positivity) hx))
  rw [div_sub' (by positivity),abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^dK),
    div_le_iff₀ (by positivity)]
  refine (abs_sub_le _ (B.sum n r) _).trans ?_
  rw [← mul_assoc ((n:ℝ)^dK)]
  exact (add_le_add hdec (hΛ r hr hr₁)).trans_eq (by ring)

end SarnakK.PrimeClasses.Kai
