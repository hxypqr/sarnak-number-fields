module

public import SarnakK.FractionalSign

/-!
# Multiplication on the real coordinate space of the ordinary law

Multiplication by an algebraic integer has an integral matrix in the
chosen coordinates. Prescribing its columns on the standard basis gives
the real linear extension. For a nonzero multiplier the ideal norm gives
a positive rational integer multiple of its inverse in the integer ring.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

def rawTime (e : Coordinates K) : 𝓞 K →+ V where
  toFun n j := (e n j : ℝ)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def timeBasis (e : Coordinates K) (i : J) : 𝓞 K :=
  e.symm (Pi.single i 1)

private theorem timeBasis_sum (e : Coordinates K) (n : 𝓞 K) :
    (∑ i, (e n i) • timeBasis e i) = n := by
  apply e.injective
  funext j
  simp only [map_sum, map_zsmul, Finset.sum_apply, timeBasis, AddEquiv.apply_symm_apply,
    Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero]
  simp

private theorem rawTime_basis (e : Coordinates K) (i : J) :
    rawTime e (timeBasis e i) = Pi.basisFun ℝ J i := by
  funext j
  change (e (timeBasis e i) j : ℝ) = _
  rw [timeBasis, e.apply_symm_apply, Pi.basisFun_apply]
  by_cases h : j = i <;> simp [Pi.single_apply, h]

def timeMul (e : Coordinates K) (a : 𝓞 K) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    ((Pi.basisFun ℝ J).constr ℝ (fun i => rawTime e (a * timeBasis e i)))

theorem timeMul_raw (e : Coordinates K) (a n : 𝓞 K) :
    timeMul e a (rawTime e n) = rawTime e (a * n) := by
  let w : 𝓞 K →+ V :=
    { toFun := fun x => rawTime e (a * x)
      map_zero' := by simp
      map_add' := by intros; simp [mul_add] }
  have hb (i : J) : timeMul e a (rawTime e (timeBasis e i)) = w (timeBasis e i) := by
    rw [rawTime_basis]
    exact (Pi.basisFun ℝ J).constr_basis ℝ (fun j => rawTime e (a * timeBasis e j)) i
  change timeMul e a (rawTime e n) = w n
  rw [← timeBasis_sum e n]
  simp only [map_sum, map_zsmul, hb]

theorem pt_mul (e : Coordinates K) (a n : 𝓞 K) (R : ℝ) :
    pt e R (a * n) = timeMul e a (pt e R n) := by
  have hp (x : 𝓞 K) : pt e R x = R⁻¹ • rawTime e x := by
    funext i
    change (e x i : ℝ) / R = R⁻¹ * (e x i : ℝ)
    rw [div_eq_mul_inv, mul_comm]
  rw [hp, hp, map_smul, timeMul_raw]

theorem timeMul_mul (e : Coordinates K) (a b : 𝓞 K) (x : V) :
    timeMul e (a * b) x = timeMul e a (timeMul e b x) := by
  have h : (timeMul e (a * b)).toLinearMap =
      (timeMul e a).toLinearMap.comp (timeMul e b).toLinearMap := by
    apply (Pi.basisFun ℝ J).ext
    intro i
    change timeMul e (a * b) (Pi.basisFun ℝ J i) =
      timeMul e a (timeMul e b (Pi.basisFun ℝ J i))
    rw [← rawTime_basis e i, timeMul_raw, timeMul_raw, timeMul_raw, mul_assoc]
  exact DFunLike.congr_fun h x

theorem timeMul_natCast (e : Coordinates K) (m : ℕ) (x : V) :
    timeMul e (m : 𝓞 K) x = (m : ℝ) • x := by
  have h : (timeMul e (m : 𝓞 K)).toLinearMap = (m : ℝ) • (LinearMap.id : V →ₗ[ℝ] V) := by
    apply (Pi.basisFun ℝ J).ext
    intro i
    change timeMul e (m : 𝓞 K) (Pi.basisFun ℝ J i) = (m : ℝ) • Pi.basisFun ℝ J i
    rw [← rawTime_basis e i, timeMul_raw, ← nsmul_eq_mul, map_nsmul, Nat.cast_smul_eq_nsmul]
  exact DFunLike.congr_fun h x

theorem timeMul_injective (e : Coordinates K) {a : 𝓞 K} (ha : a ≠ 0) :
    Function.Injective (timeMul e a) := by
  let I := Ideal.span ({a} : Set (𝓞 K))
  have hI : I ≠ ⊥ := fun h => ha (Ideal.span_singleton_eq_bot.mp h)
  have hm : (Ideal.absNorm I : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have hd : a ∣ (Ideal.absNorm I : 𝓞 K) := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem I)
  obtain ⟨b,hb⟩ := hd
  have hba : b * a = (Ideal.absNorm I : 𝓞 K) := (mul_comm b a).trans hb.symm
  intro x y h
  have he := congrArg (timeMul e b) h
  simp only [← timeMul_mul, hba, timeMul_natCast] at he
  have hc := congrArg (fun z : V => (Ideal.absNorm I : ℝ)⁻¹ • z) he
  simpa only [inv_smul_smul₀ hm] using hc

def timeMulEquiv (e : Coordinates K) {a : 𝓞 K} (ha : a ≠ 0) : V ≃L[ℝ] V :=
  (LinearEquiv.ofInjectiveEndo (timeMul e a).toLinearMap
    (timeMul_injective e ha)).toContinuousLinearEquiv

@[simp] theorem timeMulEquiv_apply (e : Coordinates K) {a : 𝓞 K} (ha : a ≠ 0) (x : V) :
    timeMulEquiv e ha x = timeMul e a x := rfl

theorem timeMul_preimage_bounded (e : Coordinates K) {a : 𝓞 K} (ha : a ≠ 0)
    {Ω : Set V} (hΩ : Bornology.IsBounded Ω) :
    Bornology.IsBounded ((timeMul e a) ⁻¹' Ω) := by
  let A := timeMulEquiv e ha
  have hc := hΩ.isCompact_closure.image A.symm.continuous
  refine hc.isBounded.subset ?_
  intro x hx
  exact ⟨A x, subset_closure hx, A.symm_apply_apply x⟩

end SarnakK.OrdinaryLaw
