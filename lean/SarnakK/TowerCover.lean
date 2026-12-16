module

public import SarnakK.TowerThreshold
public import SarnakK.RaisingBridgeCutRows

/-!
# Signed covers on all sufficiently large cubes with variable complexity
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter Topology MeasureTheory Hecke PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {k : ℕ → ℕ} {η : ℕ → ℝ}

theorem CutModel.cover_rate_strong (model : CutModel e S) (hk : TowerBound k) :
    ∃ r : ℕ → ℕ, TowerBound r ∧ ∀ {η : ℕ → ℝ},
    (∀ m, 0 < η m) → RealTowerBound (fun m => (η m)⁻¹) →
    TowerEventually (fun m i => ∀ h : ℕ, i ≤ h →
      HasSignedCover (cutWords e S (k m) h) h (r m) (η m)) := by
  obtain ⟨s,hs⟩ := model.codes
  obtain ⟨H,hH⟩ := eventually_atTop.mp (hs.and (eventually_ge_atTop 2))
  let r (m : ℕ) := s + maskDegree dK * k m + 1
  refine ⟨r,((TowerBound.const s).add ((TowerBound.const _).mul hk)).add (.const 1),?_⟩
  intro η hη hη'
  apply ((TowerEventually.index hη').and
    (TowerEventually.of_fixed (eventually_ge_atTop H))).mono
  intro m i hi h hh
  obtain ⟨⟨J,hJ,hcard,w,hw⟩,hh₂⟩ := hH h (hi.2.trans hh)
  let _ := hJ
  have hp : 1 ≤ h := by omega
  have hρ : (h:ℝ)⁻¹ ≤ η m :=
    (inv_le_comm₀ (by positivity : 0 < (h:ℝ)) (hη m)).mpr (hi.1.trans (Nat.cast_le.mpr hh))
  apply HasSignedCover.weaken _ hρ
  refine ⟨CutCode e h (k m) J,inferInstance,?_,⟨cutCover (by positivity)
    model.affine model.unit w hw⟩⟩
  have ht := Nat.mul_le_mul hcard (Nat.pow_le_pow_left (cutTraces_polynomial e hh₂) (k m))
  rw [← pow_mul,← pow_add] at ht
  simp only [CutCode,Fintype.card_option,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,r]
  rw [pow_succ]
  exact (Nat.add_le_add ht (one_le_pow₀ hp)).trans
    (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hh₂)

theorem CutModel.cover_rate (model : CutModel e S) (hk : TowerBound k)
    (hη : ∀ m, 0 < η m) (hη' : RealTowerBound (fun m => (η m)⁻¹)) :
    ∃ r : ℕ → ℕ, TowerBound r ∧
    TowerEventually (fun m i => ∀ h : ℕ, i ≤ h →
      HasSignedCover (cutWords e S (k m) h) h (r m) (η m)) := by
  obtain ⟨r,hr,h⟩ := model.cover_rate_strong hk
  exact ⟨r,hr,h hη hη'⟩

end SarnakK.PrimeTransfer
