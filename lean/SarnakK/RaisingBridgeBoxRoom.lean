module

public import SarnakK.RaisingBridgeLocalWindows

/-!
# Space for centred lattice boxes inside an enlarged annulus
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open MarkWave OrdinaryLaw Frequency
local notation "J" => Fin (Module.finrank ℚ K)

theorem centred_embedding_cap (e : Coordinates K) :
    ∃ M : ℝ, 0 < M ∧ ∀ r : ℝ, 0 ≤ r → ∀ v ∈ centredBox e r, ∀ φ : K →+* ℂ,
      ‖φ (v : K)‖ ≤ M*r := by
  let f := ((canonicalEmbedding K).comp (algebraMap (𝓞 K) K)).toAddMonoidHom
  let M := ∑ j, ‖f (timeBasis e j)‖
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨M+1,by positivity,?_⟩
  intro r hr v hv φ
  have he : v = ∑ j, (e v j) • timeBasis e j := by
    apply e.injective
    funext i
    simp only [map_sum,map_zsmul,Finset.sum_apply,timeBasis,AddEquiv.apply_symm_apply,
      Pi.smul_apply,Pi.single_apply,smul_ite,smul_zero]
    simp
  refine (norm_le_pi_norm (f v) φ).trans ?_
  calc
    ‖f v‖ = ‖∑ j, (e v j) • f (timeBasis e j)‖ := by
      conv_lhs => rw [he,map_sum]
      simp only [map_zsmul]
    _ ≤ ∑ j, ‖(e v j) • f (timeBasis e j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖f (timeBasis e j)‖ * r := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_zsmul ℝ,mul_comm,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((box_le_iff e hr v).mp hv j) (norm_nonneg _)
    _ = M*r := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hr

theorem centred_inside (e : Coordinates K) {L B : ℝ} (hL : 1 < L) (hB : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X H : ℝ, 0 < X → 0 < H → H ≤ δ*X →
      ∀ z ∈ annulus K L X, ∀ n, n-z ∈ centredBox e (B*H) →
        n ∈ annulus K (2*L) X := by
  obtain ⟨M,hM,h⟩ := centred_embedding_cap e
  have hl := zero_lt_one.trans hL
  refine ⟨(2*L*M*B)⁻¹,by positivity,?_⟩
  intro X H hX hH hle z hz n hn
  apply mem_annulus.mpr
  intro φ
  obtain ⟨hz₁,hz₂⟩ := mem_annulus.mp hz φ
  have hv : ‖φ (n:K)-φ (z:K)‖ ≤ X/(2*L) := by
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,← map_sub,← map_sub]
    refine (h _ (by positivity) _ hn φ).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hB.le) hM.le).trans_eq ?_
    field_simp
  constructor
  · have hd := norm_sub_norm_le (φ (z:K)) (φ (n:K))
    rw [norm_sub_rev] at hd
    have he : X/L = 2 * (X/(2*L)) := by field_simp
    linarith only [hz₁,hd,hv,he]
  · have hs : X/(2*L) ≤ X := div_le_self hX.le (by linarith)
    have hd := norm_sub_norm_le (φ (n:K)) (φ (z:K))
    linarith only [hz₂,hv,hd,hs,le_mul_of_one_le_left hX.le hL.le]

end SarnakK.PrimeTransfer
