module

public import SarnakK.DetectKIsolate

/-!
# Small common shifts force a resonance in the selected row
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Periodic
open NumberField Malcev Hecke Lifting Interpolation PolynomialSpace
open MeasureTheory AddCircle Vertical
open scoped Classical BigOperators

local notation "𝕋" => AddCircle (1:ℝ)
local notation "μ" => @haarAddCircle 1 inferInstance

variable {I : Type} [Fintype I] {M : ℕ} {f : (I → ℝ) → ℂ}


def form (k : I → ℤ) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, (k i:ℝ) * x i
  map_add' x y := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,
    mul_left_comm c]

theorem form_single (k : I → ℤ) (i : I) (t : ℝ) :
    form k (Pi.single i t) = (k i:ℝ)*t := by
  change (∑ j, (k j:ℝ) * (Pi.single i t : I → ℝ) j) = _
  simp [Pi.single_apply]

theorem fourier_linear (k : ℤ) (t : ℝ) :
    fourier 1 (((k:ℝ)*t:ℝ) : 𝕋) = fourier k (t:𝕋) := by
  rw [fourier_coe_apply,fourier_coe_apply]
  push_cast
  ring_nf

theorem eigen {k : I → ℤ} (h : ∀ i, Axis i (k i) f) (x : I → ℝ) :
    f x = fourier 1 ((form k x : ℝ) : 𝕋) * f 0 := by
  have he (S : Finset I) :
      f (∑ i ∈ S, Pi.single i (x i)) =
        fourier 1 ((form k (∑ i ∈ S, Pi.single i (x i)) : ℝ) : 𝕋) * f 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi,add_comm,h i,ih,map_add,form_single,coe_add,
        fourier_arg_add,fourier_linear]
      ring
  have hx : (∑ i, (Pi.single i (x i) : I → ℝ)) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [hx] using he Finset.univ

theorem resonance {k : I → ℤ} (h : ∀ i, Axis i (k i) f) (hM : 0 < M)
    (h0 : (M:ℝ)⁻¹ ≤ ‖f 0‖) {x : I → ℝ} {L : ℝ} (hs : SmallShift f x (2/L)) :
    ∃ n : ℤ, |form k x - (n:ℝ)| ≤ 2*M/L := by
  let a := form k x
  have ht := hs 0
  rw [zero_add,eigen h x,← sub_one_mul,norm_mul] at ht
  have ha : ‖(a:𝕋)‖ * (M:ℝ)⁻¹ ≤ 2/L :=
    (mul_le_mul (circle_norm_le _) h0 (by positivity) (norm_nonneg _)).trans ht
  obtain ⟨t,he,he',_⟩ := circle_representative (a:𝕋)
  have hu : ((a-t:ℝ):𝕋) = 0 := by rw [coe_sub,he,sub_self]
  obtain ⟨n,hn⟩ := (coe_eq_zero_iff _).mp hu
  rw [zsmul_eq_mul,mul_one] at hn
  refine ⟨n,?_⟩
  have hp : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  rw [show form k x - n = t by change a-_ = _; linarith only [hn],he']
  rw [← div_eq_mul_inv,div_le_iff₀ hp] at ha
  rwa [div_mul_eq_mul_div] at ha

theorem row {j : I} {m : ℤ} (hM : 4 ≤ M) (hf : Good M f)
    (hm : m.natAbs ≤ M) (ha : Axis j m f) (h0 : (M:ℝ)⁻¹ ≤ ‖f 0‖)
    {r : ℕ} (hr : Fintype.card I ≤ r) :
    ∃ k : I → ℤ, k j = m ∧ (∀ i, (k i).natAbs ≤ budget M r) ∧
      ∀ x L, SmallShift f x (2/L) → ∃ n : ℤ, |form k x - (n:ℝ)| ≤ 2*budget M r/L := by
  obtain ⟨k,g,hk,hs,hg,he,ht⟩ := spectrum hM hf hm ha h0 hr
  have hp : 0 < budget M r := lt_of_lt_of_le (by omega) (budget_ge _)
  exact ⟨k,hk,hs,fun x _ h => resonance he hp hg (ht x _ h)⟩

end SarnakK.PrimeTransfer.MarkWave.Periodic
