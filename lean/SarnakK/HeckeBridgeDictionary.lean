module

public import SarnakK.HeckeBridgeWindow
public import SarnakK.HeckeBridgeEntropy
public import SarnakK.HeckeBridgeThree

/-!
# A dictionary from polynomial covers of the aligned local words

No arithmetic hypothesis on a local word is required. In particular,
the record chosen can depend arbitrarily on all the prime marks.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer RecordFit
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Test" => (𝓞 K → ℂ)

structure GridBook (e : Coordinates K) (L Y : ℝ) (h k : ℕ) (δ : ℝ) (B : Set Test) : Prop where
  ne : B.Nonempty
  out : ∀ X ∈ B, ∀ x ∉ annulus K L (h*Y), X x = 0
  unit : ∀ X ∈ B, ∀ x, ‖X x‖ ≤ 1
  mesh : ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J),
    Fintype.card J ≤ h^k ∧ ∃ f : J → ↥(cube e h) → ℂ,
      (∀ j v, ‖f j v‖ ≤ 1) ∧ ∀ X ∈ B, gridMesh e L Y h f X δ

set_option maxHeartbeats 2600000 in
theorem BallSupply.grid_dictionary (A : BallSupply K) (e : Coordinates K)
    {L η : ℝ} (hL : 1 < L) (hη : 0 < η) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ h n b : ℕ,
      N ≤ h → N ≤ n → n ≤ b → (b+1)^4 ≤ h → h^2 ≤ 2^n →
      ∀ Y : ℝ, gridRadius K b ≤ Y → ∀ B : Set Test, GridBook e L Y h k δ B →
      A.Dictionary (annulus K L (h*Y)) (Finset.Ico n b) B η := by
  obtain ⟨C,hC,hG⟩ := annulus_grid e hL
  have hc : 0 < gridCost K C := by unfold gridCost; positivity
  let δ := η/(7*gridCost K C)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : gridCost K C * (δ + 6*δ) = η := by unfold δ; field_simp; ring
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.1 (hG δ hδ)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1
    ((gridRadius_tendsto K).eventually (eventually_ge_atTop Y₀))
  obtain ⟨a,ha,N₁,hN₁⟩ := A.mass_budget
  obtain ⟨N₂,hN₂⟩ := A.short_cutoff e
  obtain ⟨N₃,hN₃⟩ := A.period_cutoff
  obtain ⟨N₄,hN₄⟩ := eventually_atTop.1
    (polynomial_band_entropy (zero_lt_one.trans_le ha) hδ k)
  refine ⟨δ,hδ,N₀+N₁+N₂+N₃+N₄,?_⟩
  intro h n b hh hn hn' hb hk Y hY B hB
  have hp : 0 < h := lt_of_lt_of_le (by positivity) hb
  have G := hY₀ Y ((hN₀ b (by omega)).trans hY) h hp
  obtain ⟨J,hF,hne,hJ,f,hf,hmesh⟩ := hB.mesh
  let _ := hF
  let _ := hne
  have hnet := hN₄ h (by omega) b hb dK Module.finrank_pos J hJ
  refine ⟨hB.ne,hB.out,hB.unit,?_⟩
  intro i hi j hj hij X hx Z hz
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
  obtain ⟨hpi,hi'⟩ := hN₁ b i (by omega) hi₂.le
  obtain ⟨hpj,hj'⟩ := hN₁ b j (by omega) hj₂.le
  have hv (m : ℕ) (hm : n ≤ m) : ShortBand e h (A.T (2^m)) :=
    hN₂ h m (by omega) (hk.trans (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hm))
  have hper := (hN₃ b i j (by omega) hi₂.le (by omega) hj₂.le hij).trans hY
  let _ := A.single (2^i)
  let _ := A.single (2^j)
  have hb' : 1 ≤ a*((b : ℝ)+1) := one_le_mul_of_one_le_of_one_le ha
    (le_add_of_nonneg_left (by positivity))
  have ht := G.discrepancy hpi hpj (fun p hp => (A.bounds _ p hp).1)
    (fun q hq => (A.bounds _ q hq).1) (A.inj _) (A.inj _) (A.different hij)
    (hv i hi₁) (hv j hj₁) hper hb' hi' hj' hδ hnet f hf X Z
    (hB.unit X hx) (hB.unit Z hz) (hB.out X hx) (hmesh X hx) (hmesh Z hz)
  simpa only [he] using ht

end SarnakK.Hecke
