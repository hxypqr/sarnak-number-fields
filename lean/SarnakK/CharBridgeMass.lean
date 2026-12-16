module

public import SarnakK.CharBridgeProducts
public import SarnakK.CharBridgeCutoff

/-! # The positive measure controlling both atomic factors -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

variable {d i u j : ℕ} {A : BallSupply K} {w : ContDiffBump (1 : mixedEmbedding.mixedSpace K)}
  {η : MulChar (labelRing K d) ℂ} {P : Finset (𝓞 K)} {F : 𝓞 K → ℂ}
  {L X Y : ℝ}

theorem norm_smoothMark (hm : 0 < smoothMass A w u) (n : 𝓞 K) :
    ‖smoothMark A w u n‖ =
      ∑ q ∈ A.T (2^u), if q ∣ n then smoothWeight w u q / smoothMass A w u else 0 := by
  let S := (A.T (2^u)).filter (fun q => q ∣ n)
  have hp : 0 ≤ ∑ q ∈ S, smoothWeight w u q / smoothMass A w u :=
    Finset.sum_nonneg fun q _ => div_nonneg (smoothWeight_bounds _ _ _).1 hm.le
  simp only [smoothMark,weightedMark,Ideal.mem_span_singleton,← Finset.sum_filter]
  rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]

theorem norm_level_smoothMark (hm : 0 < smoothMass A w u) {n : 𝓞 K} (hn : n ≠ 0)
    (P : Finset (𝓞 K)) (j : ℕ) :
    ‖level P (smoothMark A w u) j n‖ = ∑ q ∈ A.T (2^u),
      if q ∣ n then ‖orderedMass P j n‖ * (smoothWeight w u q / smoothMass A w u) else 0 := by
  have hw : ‖(weight .liouville n:ℂ)‖ = 1 := by
    simp [weight,hn]
  rw [level,norm_mul,norm_mul,hw,one_mul,norm_smoothMark hm,Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by split <;> simp [mul_comm]

theorem firstAtom_abs (hm : 0 < smoothMass A w u)
    (η : MulChar (labelRing K d) ℂ) (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ)
    (hi : i < u) (hd : 0 < d) (hs : d ≤ 2^i) {q : 𝓞 K} (hq : q ∈ A.T (2^u)) :
    ‖firstAtom A w u η σ t q‖ =
      smoothWeight w u q / (smoothMass A w u * ((2^u:ℕ):ℝ)^dK) := by
  let : Finite (labelRing K d)ˣ := residue_units_finite K hd
  let : Fintype (labelRing K d)ˣ := Fintype.ofFinite _
  have hu := large_label_unit hq hi hd hs
  have hh : ‖η (reduceLabel K d q)‖ = 1 :=
    Complex.norm_eq_one_of_mem_rootsOfUnity (η.apply_mem_rootsOfUnity hu.unit)
  have hn := (prime_sign (A.bounds _ _ hq).1).1
  rw [firstAtom,norm_div,norm_mul,norm_mul,hh,archPhase_unit σ t hn,mul_one,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (smoothWeight_bounds w u q).1,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]

theorem secondAtom_abs (hY : 0 < Y) (hF : EigenResidue η F)
    (P : Finset (𝓞 K)) (j : ℕ) (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ)
    (c : LowerCutoff K L) (m : 𝓞 K) :
    ‖secondAtom P j F σ t c.W Y m‖ ≤ ‖orderedMass P j m‖/Y^dK := by
  by_cases hn : m = 0
  · simp only [hn,secondAtom,phaseWeight,weight_zero,Complex.ofReal_zero,zero_mul,mul_zero,
      zero_div,norm_zero]
    positivity
  have hh : ‖(weight .liouville m:ℂ)‖ = 1 := by simp [weight,hn]
  rw [secondAtom,phaseWeight,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    norm_mul,norm_mul,norm_mul,norm_mul,hh,one_mul,archPhase_unit σ t hn,mul_one]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _)
    ((mul_le_of_le_one_right (norm_nonneg _) (c.bounded _)).trans (hF.norm m hn))) (by positivity)

end SarnakK.PrimeTransfer
