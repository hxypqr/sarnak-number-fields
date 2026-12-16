module

public import SarnakK.MixedKKaiDigit

/-!
# The logarithmic threshold survives integer encoding
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open Hecke Hecke.CoordinateInverse
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


open OrdinaryLaw

def extent (N : ℕ) := centredSide N + 1

def coded (e : Coordinates K) (N : ℕ) (M : ℝ) (f : 𝓞 K → ℝ) :=
  digitInput e (extent N) (centredOffset e N) M f

theorem extent_formula (N : ℕ) : extent N = 2*N+1 := by
  rw [extent,centredSide,Nat.floor_natCast]

theorem extent_pos (N : ℕ) : 0 < extent N := Nat.succ_pos _

theorem count_ratio (e : Coordinates K) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      let I := intSegment (codeLength K (extent N))
      let B := centredBox e N
      0 < ((cubesIn B m).card:ℝ) ∧
        ((cubesIn I m).card:ℝ) ≤ Real.log (N:ℝ) * ((cubesIn B m).card:ℝ) := by
  let D := dK*(m+1)
  let V := halfVolume dK m
  have hv : 0 < V := halfVolume_pos dK m
  filter_upwards [cubes_lower e m,logN_tendsto.eventually
    (eventually_ge_atTop (12^D/V)),eventually_gt_atTop 0] with N hn hL hN
  intro I B
  have h₁ : 0 < ((cubesIn B m).card:ℝ) := (show 0 < V*(N:ℝ)^D by positivity).trans_le hn
  have h₂ := (div_le_iff₀ hv).mp hL
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hcount : (cubesIn I m).card ≤ (12*N)^D := by
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
      ← pow_succ',card_intSegment,codeLength,← pow_mul,extent_formula]
    exact Nat.pow_le_pow_left (by omega) _
  refine ⟨h₁,(show ((cubesIn I m).card:ℝ) ≤ (12*(N:ℝ))^D by exact_mod_cast hcount).trans ?_⟩
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn hlog)

theorem code_bounded (e : Coordinates K) (N : ℕ) {M : ℝ} (hM : 0 < M)
    {f : 𝓞 K → ℝ} (hf : ∀ x ∈ centredBox e N, |f x| ≤ M) (n : ℤ) :
    |coded e N M f n| ≤ 1 := by
  unfold coded digitInput
  apply digitLift_bounded
  intro x hx
  rw [abs_div,abs_of_pos hM,div_le_one hM]
  exact hf _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)

theorem retain_log {a b u v L : ℝ} (A k t : ℕ) (ht : 0 < t)
    (ha : 0 < a) (hb : b ≤ L*a) (hv : 0 ≤ v) (hL : 1 ≤ L)
    (hu : (L^A)⁻¹ ≤ u) (he : b*v^t = a*u^t/(L^k)^t) :
    (L^(A+k+1))⁻¹ ≤ v := by
  have hl := zero_lt_one.trans_le hL
  have h : 0 < L^t * a := by positivity
  apply le_of_pow_le_pow_left₀ ht.ne' hv
  apply le_of_mul_le_mul_left _ h
  calc
    _ = a*((L^A)⁻¹)^t/(L^k)^t := by
      rw [pow_succ,pow_add,inv_pow,inv_pow,mul_pow,mul_pow]
      field_simp
    _ ≤ a*u^t/(L^k)^t := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) ha.le) (by positivity)
    _ = b*v^t := he.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (hb.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hL ht.ne') ha.le)) (by positivity)

theorem code_large (e : Coordinates K) {m : ℕ} (hm : 0 < m)
    (A k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ f : 𝓞 K → ℝ,
      (Real.log (N:ℝ)^A)⁻¹ ≤ boxUniformity (centredBox e N) m f →
      (Real.log (N:ℝ)^(A+k+1))⁻¹ ≤
        boxUniformity (positiveInterval (codeLength K (extent N))) m
          (coded e N (Real.log (N:ℝ)^k) f) := by
  filter_upwards [count_ratio e m,logN_tendsto.eventually (eventually_ge_atTop 1)] with
    N h hL f hf
  refine retain_log A k (2^m) (by positivity : 0 < (2:ℕ)^m)
    h.1 h.2 (boxUniformity_nonneg _ hm _) hL hf ?_
  rw [boxUniformity_pow (centredBox e N) hm,mul_div_cancel₀ _ h.1.ne']
  exact digit_raw e (extent_pos N) (centredOffset e N) _ f hm

end SarnakK.PrimeClasses.Kai
