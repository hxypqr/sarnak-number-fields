module

public import SarnakK.HeckeBridgeWindowRate
public import SarnakK.HeckeBridgeEntropyRate
public import SarnakK.HeckeBridgeDictionary
public import SarnakK.RaisingBridgeRate

/-!
# Simultaneous mark removal on the varying grid dictionaries
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Test" => (𝓞 K → ℂ)

open RecordFit

variable {A : BallSupply K} {H : ℕ → BallSupply K}
    {e : Coordinates K} {L Y C δ ε : ℝ} {h : ℕ}

theorem relax_grid_error (G : AnnulusGrid e L Y h C δ) (he : δ ≤ ε) :
    AnnulusGrid e L Y h C ε := by
  refine { G with error := G.error.trans he, variation := ?_ }
  intro y v
  exact (G.variation y v).trans
    (mul_le_mul_of_nonneg_right he (by unfold OrdinaryLaw.mass; positivity))

theorem grid_precision_rate (e : Coordinates K) (hL : 1 < L)
    {η : ℕ → ℝ} (hη : ∀ m, 0 < η m) (hη' : RealTowerBound (fun m => (η m)⁻¹)) :
    ∃ C : ℝ, ∃ δ : ℕ → ℝ, 0 < C ∧ (∀ m, 0 < δ m) ∧
      RealTowerBound (fun m => (δ m)⁻¹) ∧ (∀ m, gridCost K C * (δ m + 6*δ m) = η m) ∧
      TowerEventually (fun m i => ∀ Y : ℝ, gridRadius K i ≤ Y →
        ∀ h : ℕ, 0 < h → AnnulusGrid e L Y h C (δ m)) := by
  obtain ⟨C,M,hC,hM,hG⟩ := grid_at_rate e hL
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp hG
  have hc : 0 < gridCost K C := by unfold gridCost; positivity
  let δ (m : ℕ) := η m/(7*gridCost K C)
  have hδ (m) : 0 < δ m := by have := hη m; unfold δ; positivity
  have hd : RealTowerBound (fun m => (δ m)⁻¹) :=
    hη'.inv_quotient (.const _) (fun _ => by positivity)
  refine ⟨C,δ,hC,hδ,hd,fun m => by unfold δ; field_simp; ring,?_⟩
  apply (TowerEventually.grid K ((RealTowerBound.const Y₀).maximum
    ((RealTowerBound.const M).div hd (fun m => (hδ m).le)))).mono
  intro m i hi Y hY h hh
  have G := hY₀ Y (((le_max_left _ _).trans hi).trans hY) h hh
  apply relax_grid_error G
  rw [div_le_iff₀ G.large,mul_comm]
  exact (div_le_iff₀ (hδ m)).mp (((le_max_right _ _).trans hi).trans hY)

set_option maxHeartbeats 2700000 in
theorem BallSupply.ControlledSupply.dictionary_rate (hs : BallSupply.ControlledSupply H)
    (hr : ∀ m, (H m).r ≤ A.r) (e : Coordinates K) (hL : 1 < L)
    {η : ℕ → ℝ} (hη : ∀ m, 0 < η m) (hη' : RealTowerBound (fun m => (η m)⁻¹))
    {k : ℕ → ℕ} (hk : TowerBound k) :
    ∃ δ : ℕ → ℝ, (∀ m, 0 < δ m) ∧ RealTowerBound (fun m => (δ m)⁻¹) ∧
      ∃ N : ℕ → ℕ, TowerBound N ∧ ∀ m h n b : ℕ,
      N m ≤ h → N m ≤ n → n ≤ b → (b+1)^4 ≤ h → h^2 ≤ 2^n →
      ∀ Y : ℝ, gridRadius K b ≤ Y → ∀ B : Set Test,
      GridBook e L Y h (k m) (δ m) B →
      (H m).Dictionary (annulus K L (h*Y)) (Finset.Ico n b) B (η m) := by
  obtain ⟨C,δ,_,hδ,hd,he,N₀,h₀,hG⟩ := grid_precision_rate e hL hη hη'
  obtain ⟨a,ha,ha',N₁,h₁,hN₁⟩ := hs.mass_rate
  obtain ⟨N₂,hN₂⟩ := A.short_cutoff e
  obtain ⟨N₃,hN₃⟩ := A.period_cutoff
  obtain ⟨N₄,h₄,hN₄⟩ := band_entropy_rate (fun m => zero_lt_one.trans_le (ha m)) hδ ha' hd hk
  refine ⟨δ,hδ,hd,fun m => N₀ m+N₁ m+N₂+N₃+N₄ m,
    (((h₀.add h₁).add (.const N₂)).add (.const N₃)).add h₄,?_⟩
  intro m h n b hh hn hn' hb hk Y hY B hB
  dsimp only at hh hn
  have hp : 0 < h := lt_of_lt_of_le (by positivity) hb
  have G := hG m b (by omega) Y hY h hp
  obtain ⟨J,hF,hne,hJ,f,hf,hmesh⟩ := hB.mesh
  let _ := hF
  let _ := hne
  have hnet := hN₄ m h (by omega) b hb dK Module.finrank_pos J hJ
  refine ⟨hB.ne,hB.out,hB.unit,?_⟩
  intro i hi j hj hij X hx Z hz
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
  obtain ⟨hpi,hi'⟩ := hN₁ m i (by omega) b hi₂.le
  obtain ⟨hpj,hj'⟩ := hN₁ m j (by omega) b hj₂.le
  have hv (u : ℕ) (hu : n ≤ u) : ShortBand e h ((H m).T (2^u)) :=
    sub_short (A.subball (H m) (hr m) _) (hN₂ h u (by omega)
      (hk.trans (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hu)))
  have hper := (BallSupply.sub_period_bound (hr m) hij).trans
    ((hN₃ b i j (by omega) hi₂.le (by omega) hj₂.le hij).trans hY)
  let _ := (H m).single (2^i)
  let _ := (H m).single (2^j)
  have hb' : 1 ≤ a m*((b : ℝ)+1) := one_le_mul_of_one_le_of_one_le (ha m)
    (le_add_of_nonneg_left (by positivity))
  have ht := G.discrepancy hpi hpj (fun p hp => ((H m).bounds _ p hp).1)
    (fun q hq => ((H m).bounds _ q hq).1) ((H m).inj _) ((H m).inj _) ((H m).different hij)
    (hv i hi₁) (hv j hj₁) hper hb' hi' hj' (hδ m) hnet f hf X Z
    (hB.unit X hx) (hB.unit Z hz) (hB.out X hx) (hmesh X hx) (hmesh Z hz)
  simpa only [he m] using ht

end SarnakK.Hecke

