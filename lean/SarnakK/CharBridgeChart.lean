module

public import SarnakK.CharBridgeCoordinate

/-! # A logarithmic chart using one coordinate per absolute value and one per angle -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K


variable (K) in
def coordEquiv : Fin dK ≃ (InfinitePlace K ⊕ {v : InfinitePlace K // v.IsComplex}) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_sum,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    change dK = InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K +
      InfinitePlace.nrComplexPlaces K
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank]
    omega)

def rayIndex (v : InfinitePlace K) : Fin dK := (coordEquiv K).symm (.inl v)

def angleIndex (v : {v : InfinitePlace K // v.IsComplex}) : Fin dK :=
  (coordEquiv K).symm (.inr v)

def logCoord (x : Vˣ) (i : Fin dK) : ℝ :=
  Sum.elim (fun v => Real.log (normAtPlace v x.val)) (fun v => Complex.arg (x.val.2 v))
    (coordEquiv K i)

theorem logCoord_ray (x : Vˣ) (v : InfinitePlace K) :
    logCoord x (rayIndex v) = Real.log (normAtPlace v x.val) := by
  simp [logCoord,rayIndex]

theorem logCoord_angle (x : Vˣ) (v : {v : InfinitePlace K // v.IsComplex}) :
    logCoord x (angleIndex v) = Complex.arg (x.val.2 v) := by
  simp [logCoord,angleIndex]

variable (K)

def expValue (u : Fin dK → ℝ) : V :=
  (fun v => Real.exp (u (rayIndex v.val)),
    fun v => Complex.exp ((u (rayIndex v.val):ℂ) + (u (angleIndex v):ℂ)*Complex.I))

theorem expValue_zero : expValue K 0 = 1 := by
  ext v <;> simp [expValue]

theorem expValue_add (u v : Fin dK → ℝ) :
    expValue K (u+v) = expValue K u * expValue K v := by
  apply Prod.ext
  · funext i
    simp [expValue,Real.exp_add]
  · funext i
    simp only [expValue,Pi.add_apply,Complex.ofReal_add,Prod.snd_mul,Pi.mul_apply]
    rw [← Complex.exp_add]
    congr 1
    ring

def expCoord (u : Fin dK → ℝ) : Vˣ :=
  ⟨expValue K u, expValue K (-u),
    by rw [← expValue_add,add_neg_cancel,expValue_zero],
    by rw [← expValue_add,neg_add_cancel,expValue_zero]⟩

theorem expCoord_add (u v : Fin dK → ℝ) :
    expCoord K (u+v) = expCoord K u * expCoord K v :=
  Units.ext (expValue_add K u v)

theorem expCoord_neg (u : Fin dK → ℝ) :
    expCoord K (-u) = (expCoord K u)⁻¹ := Units.ext rfl

theorem expCoord_zero : expCoord K 0 = 1 := Units.ext (expValue_zero K)

theorem expCoord_real (u : Fin dK → ℝ) (v : {v : InfinitePlace K // v.IsReal}) :
    (expCoord K u).val.1 v = Real.exp (u (rayIndex v.val)) := rfl

theorem expCoord_complex (u : Fin dK → ℝ) (v : {v : InfinitePlace K // v.IsComplex}) :
    (expCoord K u).val.2 v =
      Complex.exp ((u (rayIndex v.val):ℂ) + (u (angleIndex v):ℂ)*Complex.I) := rfl

end SarnakK.PrimeTransfer.ArchPeriod