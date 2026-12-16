module

public import SarnakK.RowSignSingle
public import SarnakK.RowSignIdealPower
public import SarnakK.RowSignBallFibre
public import SarnakK.PrimeBall

/-!
# Uniform prime-element log sums on archimedean balls from the linear-forms estimate
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw Frequency Hecke Metric
variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "V" => mixedEmbedding.mixedSpace K

private theorem power_saving {C : ℝ} (hC : 1 ≤ C) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ X : ℝ, n ≤ X →
      M * (C * Real.sqrt X * (Real.log X / Real.log 2 + 1)) * Real.log X ≤
        X / Real.log n := by
  let H := M*C*((Real.log 2)⁻¹ + 1)
  have ht : ∀ᶠ X : ℝ in atTop, H * Real.log X ^ 3 ≤ Real.sqrt X := by
    have hl := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ)
      (by norm_num : (0:ℝ)<1/2)).const_mul_left H
    filter_upwards [hl.eventuallyLE] with X hx
    rw [Real.norm_eq_abs,Real.norm_eq_abs,← Real.sqrt_eq_rpow,Real.rpow_natCast,
      abs_of_nonneg (Real.sqrt_nonneg _)] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨b,hb⟩ := eventually_atTop.mp ht
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1),eventually_gt_atTop 0] with n hn hl hn'
  change 1 ≤ Real.log n at hl
  intro X hX
  have hX' : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hlog := Real.log_le_log (by positivity) hX
  have ha : 1 ≤ Real.log X := hl.trans hlog
  have h₁ : Real.log X / Real.log 2 + 1 ≤ ((Real.log 2)⁻¹ + 1)*Real.log X := by
    rw [add_mul,one_mul,mul_comm,← div_eq_mul_inv]
    linarith
  refine le_trans ?_ (div_le_div_of_nonneg_left hX'.le (zero_lt_one.trans_le hl) hlog)
  rw [le_div_iff₀ (zero_lt_one.trans_le ha)]
  calc
    _ ≤ M * (C * Real.sqrt X * (((Real.log 2)⁻¹ + 1)*Real.log X)) *
        Real.log X * Real.log X := by gcongr
    _ = H * Real.log X^3 * Real.sqrt X := by unfold H; ring
    _ ≤ Real.sqrt X * Real.sqrt X :=
      mul_le_mul_of_nonneg_right (hb _ (hn.trans hX)) (Real.sqrt_nonneg _)
    _ = X := Real.mul_self_sqrt hX'.le

private theorem singleton_saving {C : ℝ} (hC : 0 < C) {n L : ℕ} (hL : 0 < L)
    (hn : 0 < n) (hl : 1 ≤ Real.log n) (d : ℕ) :
    C * ((L*n:ℕ):ℝ)^d / Real.log ((L*n:ℕ):ℝ) ^ 2 ≤
      C * (L:ℝ)^d * (n:ℝ)^d / Real.log n := by
  have h : Real.log n ≤ Real.log ((L*n:ℕ):ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_left n hL)
  refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ C * ((L*n:ℕ):ℝ)^d)
    (zero_lt_one.trans_le hl) (h.trans (le_self_pow₀ (hl.trans h) (by decide : 2 ≠ 0)))).trans_eq ?_
  rw [Nat.cast_mul,mul_pow,mul_assoc]

/-- An error bound uniform for every radius in a fixed subinterval
of (0,1) with no positive lower bound on the radius. -/
def UniformBallLog (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ r₀ : ℝ, r₀ < 1 →
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, 0 < r → r ≤ r₀ →
    ∀ T : ℕ → Finset (𝓞 K), FullBall T r →
    |(∑ y ∈ T n, Real.log (Ideal.absNorm (Ideal.span {y}):ℝ)) /
      (n:ℝ)^(Module.finrank ℚ K) - c * r^(Module.finrank ℚ K)| ≤ C / Real.log n

set_option maxHeartbeats 1200000 in
theorem KaiLinear.ball_log {e : Coordinates K} (h : KaiLinear e) : UniformBallLog K := by
  obtain ⟨b,hb,L,hL,hΩ⟩ := ballGeometry e
  have hz := dedekindZeta_residue_pos K
  obtain ⟨C,hC,hS⟩ := h.singleton
  obtain ⟨B,hB,hN⟩ := ballNormBound K
  obtain ⟨A,hA,hI⟩ := prefix_ideal_count K
  refine ⟨b * (dedekindZeta_residue K)⁻¹,by positivity,?_⟩
  intro r₀ hr₀
  obtain ⟨M,hM⟩ := ballFibreBound e hr₀
  have ht : Tendsto (fun n : ℕ => L*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hL) tendsto_id
  refine ⟨C * (L:ℝ)^dK + B,by positivity,?_⟩
  filter_upwards [ht.eventually hS,power_saving hA M,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1),eventually_gt_atTop 0] with n hΛ hpow hlog hn
  change 1 ≤ Real.log n at hlog
  intro r hr hr' T hT
  have hr₁ : r ≤ 1 := hr'.trans hr₀.le
  obtain ⟨Ω,hc,hm,hb',hv,D,hD,hD'⟩ := hΩ n hn r hr hr₁
  have hraw := hΛ Ω hc hm hb' D hD
  rw [hv] at hraw
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  let X := B * (n:ℝ)^dK
  have hx : (n:ℝ) ≤ X := (le_self_pow₀ hn' (Module.finrank_pos (R := ℚ) (M := K)).ne').trans
    (le_mul_of_one_le_left (by positivity) hB)
  have he := proper_power_cost hI (hn'.trans hx) D
    (fun x hd => hN _ hn hr₁ x ((hD' x).mp hd)) M
    (hM hr' D (fun x hd => (hD' x).mp hd))
  have heq : D.filter (fun x => Prime (Ideal.span {x})) = T n := by
    ext x
    rw [Finset.mem_filter,hD',hT]
    exact ⟨fun a => ⟨hn,a.2,a.1⟩,fun a => ⟨a.2.2,a.2.1⟩⟩
  rw [heq,abs_sub_comm] at he
  have herr := (abs_sub_le _ (∑ x ∈ D, principalMangoldt x) _).trans
    (add_le_add (he.trans (hpow X hx)) (hraw.trans (singleton_saving hC hL hn hlog dK)))
  rw [div_sub' (by positivity),abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^dK),
    div_le_iff₀ (by positivity)]
  rw [show (n:ℝ)^dK * (b * (dedekindZeta_residue K)⁻¹ * r^dK) =
    ((n:ℝ)*r)^dK * b * (dedekindZeta_residue K)⁻¹ by ring]
  exact herr.trans_eq (by unfold X; ring)

end SarnakK.PrimeClasses
