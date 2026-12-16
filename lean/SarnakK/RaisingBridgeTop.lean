module

public import SarnakK.RaisingBridgeTowerWitness
public import SarnakK.HeckeBridgeSchedule

/-!
# The remaining top-level estimate

Only one clipped atom at the last level is tested against the marked
correlation. The height restriction may be the exact matching interval
or a broader region if a stronger estimate is available.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Amplification

def TopCells (A : BallSupply K) (e : Coordinates K) (S : Set (𝓞 K → ℂ))
    (good : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ L : ℝ, 1 < L → ∀ D : ℕ, 1 < D → ∃ B J : ℕ, D ≤ B ∧ 2 ≤ J ∧
    ∀ k : ℕ, ∀ ξ c ε : ℝ, 0 < ξ → 0 < c → 0 < ε →
    ∀ᶠ t : ℕ in atTop, ∀ h : ℕ, (∃ a : ℕ, h = 2^a) → t^8 ≤ h → h ≤ (t+1)^19 → h ≤ 2^t →
      D^7 ≤ t → ∀ Y : ℝ, gridRadius K (D*t) ≤ Y → good D t Y →
      ∀ i ∈ Finset.Ico t (D*t), ∀ P, A.Cell i ξ c P →
      ∀ X ∈ cutMesh e S k (2^J*(8*L)) Y (towerSide i h (J-1)),
      ∀ u ∈ Finset.Ico (B*t) (D*(B*t)), |totalPair P (A.T (2^u)) J X| ≤ ε

theorem terminal_scale {D i t h : ℕ} {Y : ℝ}
    (hd : ∃ a : ℕ, h = 2^a) (h₁ : t^8 ≤ h) (h₂ : h ≤ (t+1)^19)
    (h₃ : h ≤ 2^t) (hD : D^7 ≤ t) (hY : gridRadius K (D*t) ≤ Y)
    (hi : i ∈ Finset.Ico t (D*t)) : ShortScale K i h Y := by
  obtain ⟨ht,hu⟩ := Finset.mem_Ico.mp hi
  refine ⟨hd,?_,h₂.trans (Nat.pow_le_pow_left (Nat.succ_le_succ ht) _),
    h₃.trans (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) ht),
    (gridRadius_mono K hu.le).trans hY⟩
  calc
    _ ≤ (D*t)^7 := Nat.pow_le_pow_left hu _
    _ ≤ t*t^7 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ hD
    _ = t^8 := (pow_succ' t 7).symm
    _ ≤ _ := h₁

set_option maxHeartbeats 1500000 in
theorem CutModel.mesh_terminal {e : Coordinates K} {S : Set (𝓞 K → ℂ)}
    {A : BallSupply K} {good : ℕ → ℕ → ℝ → Prop}
    (model : CutModel e S) (apx : CellCutApproximation A e S) (top : TopCells A e S good) :
    A.MeshTerminalAt e S good := by
  intro L hL D hD
  obtain ⟨B,J,hB,hJ,hupper⟩ := top L hL D hD
  refine ⟨B,J,hB,hJ,?_⟩
  intro M R η hM hR hη d k
  obtain ⟨ξ,C,G,hξ,hC,hG,hw⟩ := model.tower_witness apx hL hJ (by positivity) hR d k
  refine ⟨ξ,hξ,?_⟩
  intro c hc
  have he := (explicit_cutoffs d (by positivity) hR C hG).1
  obtain ⟨i₀,hi₀⟩ := eventually_atTop.1 (hw c hc)
  refine ⟨C,G,hC,hG,?_⟩
  filter_upwards [hupper (towerCuts K k (2*(d.N+J))) ξ c (atomCutoff d C) hξ hc he,
    eventually_ge_atTop i₀] with t hu ht
  intro h hd h₁ h₂ h₃ h₄ Y hY hgood F hF i hi P hp
  have hs := terminal_scale hd h₁ h₂ h₃ h₄ hY hi
  have htop := hu h hd h₁ h₂ h₃ h₄ Y hY hgood i hi P hp
  obtain ⟨hcard,hW⟩ := hi₀ i (ht.trans (Finset.mem_Ico.mp hi).1) hs hp
    (Finset.Ico (B*t) (D*(B*t))) (fun u => A.T (2^u)) htop
  exact ⟨hcard,hW F hF⟩

end SarnakK.PrimeTransfer
