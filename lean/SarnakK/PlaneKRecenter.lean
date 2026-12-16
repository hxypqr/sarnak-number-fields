module

public import SarnakK.PlaneKInverse

/-!
# Recentring a logarithmic row when the selected graph uses shifted windows
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open MarkGraph

theorem logCoord_mul {a b : Vˣ} (ha : ‖a.val-1‖ ≤ 1/2) (hb : ‖b.val-1‖ ≤ 1/2) :
    logCoord (a*b) = logCoord a + logCoord b := by
  funext j
  obtain ⟨v,rfl⟩ := (coordEquiv K).symm.surjective j
  rcases v with v|v
  · rw [← rayIndex,Pi.add_apply,logCoord_ray,logCoord_ray,logCoord_ray,
      Units.val_mul,map_mul,Real.log_mul (unitPlace_pos _ _).ne' (unitPlace_pos _ _).ne']
  have h (c : Vˣ) (hc : ‖c.val-1‖ ≤ 1/2) :
      c.val.2 v ≠ 0 ∧ |(c.val.2 v).arg| ≤ 1 := by
    have hs := logCoord_diff hc (y:=1) (by simp) (angleIndex v)
    rw [logCoord_one,sub_zero,logCoord_angle,Units.val_one] at hs
    have hv := unitPlace_pos c v.val
    rw [normAtPlace_apply_of_isComplex v.property] at hv
    exact ⟨norm_pos_iff.mp hv,by linarith⟩
  obtain ⟨h₁,h₃⟩ := h a ha
  obtain ⟨h₂,h₄⟩ := h b hb
  rw [← angleIndex,Pi.add_apply,logCoord_angle,logCoord_angle,logCoord_angle]
  apply Complex.arg_mul h₁ h₂
  rw [abs_le] at h₃ h₄
  constructor <;> linarith [Real.pi_gt_three]

theorem localWave_recenter {x z n : 𝓞 K} (W : J → ℝ)
    (ha : ‖(atCentre x z).val-1‖ ≤ 1/2) (hb : ‖(atCentre z n).val-1‖ ≤ 1/2) :
    localWave W x n = localWave W x z * localWave W z n := by
  have he : atCentre x n = atCentre x z * atCentre z n := by
    simp [atCentre,mul_assoc]
  simp only [localWave,he,logCoord_mul ha hb,Pi.add_apply,mul_add,
    Finset.sum_add_distrib,Circle.exp_add,Circle.coe_mul]

theorem GoodVertices.recenter {ι : Type} {x z : ι → 𝓞 K} {I : ι → Set (𝓞 K)}
    {e : Coordinates K} {g : ι → 𝓞 K → ℂ} {X H : ℝ} {D M R : ℕ}
    (h : GoodVertices e z I g X H D M R)
    (ha : ∀ i, ‖(atCentre (x i) (z i)).val-1‖ ≤ 1/2)
    (hb : ∀ i, ∀ n ∈ I i, ‖(atCentre (z i) n).val-1‖ ≤ 1/2) :
    GoodVertices e x I g X H D M R := by
  obtain ⟨S,hS,W,hW,hs⟩ := h
  refine ⟨S,hS,W,hW,?_⟩
  intro i hi
  obtain ⟨m,Q,b,r,hm,hm',h₁,h₂,h₃⟩ := hs i hi
  have hw := localWave_unit W (x i) (z i)
  refine ⟨m,Q,b / localWave W (x i) (z i),r,hm,hm',?_,h₂,?_⟩
  · rwa [norm_div,hw,div_one]
  intro n hn
  rw [h₃ _ hn,localWave_recenter W (ha _) (hb i n hn)]
  have hne := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  field_simp

theorem shifted_site {e : Coordinates K} {B : ℝ} {x n : 𝓞 K}
    (hB : 0 ≤ B) (h : n-x ∈ centredBox e B) :
    n-(x+centredOffset e B) ∈ centredBox e (2*B) := by
  rw [← sub_sub,mem_centredBox]
  intro i
  rw [map_sub]
  refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add
    ((mem_centredBox ..).mp h i) ((mem_centredBox ..).mp (offset_mem e B) i)).trans ?_)
  apply Nat.le_floor
  rw [Nat.cast_add,two_mul]
  exact add_le_add (Nat.floor_le hB) (Nat.floor_le hB)

end SarnakK.PrimeTransfer.ArchPeriod
