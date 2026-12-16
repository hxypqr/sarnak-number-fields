module

public import SarnakK.CharBridgeSecond
public import SarnakK.RaisingBridgeOpenMark

/-! # Normalized atoms of the two marked frequency factors -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {d i u : ℕ}
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

theorem large_label_unit {A : BallSupply K} {q : 𝓞 K} (hq : q ∈ A.T (2^u))
    (hi : i < u) (hd : 0 < d) (hs : d ≤ 2^i) : IsUnit (reduceLabel K d q) := by
  by_contra hn
  have hv : Ideal.absNorm (Ideal.span {q}) ≤ d^dK :=
    small_nonunit ⟨q,(A.bounds _ _ hq).1⟩ hd hn
  have h₂ : d*2 ≤ 2^u := (Nat.mul_le_mul_right 2 hs).trans
    ((pow_succ 2 i).symm.le.trans (Nat.pow_le_pow_right (by norm_num) hi))
  have h₃ : (d:ℝ)*2 ≤ ((2^u:ℕ):ℝ) := by exact_mod_cast h₂
  have h₄ := pow_le_pow_left₀ (by positivity) h₃ dK
  rw [mul_pow] at h₄
  have h₅ : (d:ℝ)^dK*2 ≤ ((2^u:ℕ):ℝ)^dK :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ (show (1:ℝ) ≤ 2 by norm_num)
      Module.finrank_pos.ne') (by positivity)).trans h₄
  have h₆ : (Ideal.absNorm (Ideal.span {q}) : ℝ) ≤ (d:ℝ)^dK := by exact_mod_cast hv
  linarith [(A.bounds _ _ hq).2.1,show 0 < ((2^u:ℕ):ℝ)^dK by positivity]

def firstAtom (A : BallSupply K) (w : ContDiffBump (1 : V)) (u : ℕ)
    (η : MulChar (labelRing K d) ℂ) (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ) (q : 𝓞 K) :=
  (smoothWeight w u q : ℂ) * η (reduceLabel K d q) * archPhase σ t q /
    ((smoothMass A w u * ((2^u : ℕ) : ℝ)^dK : ℝ) : ℂ)

def firstFactor (A : BallSupply K) (w : ContDiffBump (1 : V)) (u : ℕ)
    (η : MulChar (labelRing K d) ℂ) (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ) :=
  ∑ q ∈ A.T (2^u), firstAtom A w u η σ t q

def secondAtom (P : Finset (𝓞 K)) (j : ℕ) (F : 𝓞 K → ℂ) (σ : ↥(normOne K) →ₜ* Circle)
    (t : ℝ) (W : C(V, ℂ)) (Y : ℝ) (x : 𝓞 K) :=
  orderedMass P j x * phaseWeight F σ t W Y x / ((Y^dK : ℝ) : ℂ)

theorem secondAtom_finite (P : Finset (𝓞 K)) (j : ℕ) (F : 𝓞 K → ℂ)
    (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ) (W : C(V, ℂ)) (hW : HasCompactSupport W)
    {Y : ℝ} (hY : 0 < Y) : Function.HasFiniteSupport (secondAtom P j F σ t W Y) := by
  exact (element_finite_support W hW hY).subset (fun x hx hz => hx (by
    rw [secondAtom,phaseWeight,hz,mul_zero,mul_zero,zero_div]))

theorem secondAtom_sum (P : Finset (𝓞 K)) (j : ℕ) (F : 𝓞 K → ℂ)
    (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ) (W : C(V, ℂ)) (Y : ℝ) :
    ∑' x, secondAtom P j F σ t W Y x = secondFactor P j F σ t W Y := by
  simp only [secondAtom,secondFactor,tsum_div_const]

theorem norm_firstAtom_sum (A : BallSupply K) (w : ContDiffBump (1 : V))
    (hm : 0 < smoothMass A w u)
    (η : MulChar (labelRing K d) ℂ) (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ)
    (hi : i < u) (hd : 0 < d) (hs : d ≤ 2^i) :
    ∑ q ∈ A.T (2^u), ‖firstAtom A w u η σ t q‖ ≤ 5/4 := by
  let : Finite (labelRing K d)ˣ := residue_units_finite K hd
  let : Fintype (labelRing K d)ˣ := Fintype.ofFinite _
  have hp : 0 < ((2^u:ℕ):ℝ)^dK := by positivity
  have he : 5/4 = (5/4 * ((2^u:ℕ):ℝ)^dK * smoothMass A w u) /
      (smoothMass A w u * ((2^u:ℕ):ℝ)^dK) := by field_simp
  rw [he,smoothMass,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_le_sum (fun q hq => ?_)
  have hu := large_label_unit hq hi hd hs
  have hh : ‖η (reduceLabel K d q)‖ = 1 :=
    Complex.norm_eq_one_of_mem_rootsOfUnity (η.apply_mem_rootsOfUnity hu.unit)
  have hn := (prime_sign (A.bounds _ q hq).1).1
  rw [firstAtom,norm_div,norm_mul,norm_mul,hh,archPhase_unit σ t hn,mul_one,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (smoothWeight_bounds w u q).1,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hm hp)]
  refine div_le_div_of_nonneg_right ?_ (mul_pos hm hp).le
  rw [← mul_div_assoc,le_div_iff₀ (show 0 < ‖normN q‖ from
    (Complex.norm_natCast _).symm ▸ elemNorm_pos hn),mul_comm]
  rw [normN,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (A.bounds _ _ hq).2.2 (smoothWeight_bounds w u q).1

end SarnakK.PrimeTransfer
