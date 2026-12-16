module

public import SarnakK.RaisingBridgeMarkWindow
public import SarnakK.RaisingBridgeSlideTop

/-!
# The matched endpoint from a logarithmic marked estimate

The lower exponent for the large primes is chosen before the number
of ordered marks and the upper exponent of the side. This is the
uniformity needed in the choice of the terminal height.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

def MarkedDecay (A : BallSupply K) (e : Coordinates K) (S : Set (𝓞 K → ℂ)) : Prop :=
  ∀ a : ℕ, 0 < a → ∃ b : ℕ, 1 < b ∧ ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J →
    ∀ k : ℕ, ∀ L ε : ℝ, 1 < L → 0 < ε →
    ∀ᶠ X : ℝ in atTop, ∀ i u H : ℕ, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
        SlideBound e S k (level P (orderedMass (A.T (2^u)) 1) J) L X H ε

variable {A : BallSupply K} {e : Coordinates K} {S : Set (𝓞 K → ℂ)}

set_option maxHeartbeats 1200000 in
theorem MarkedDecay.slides (h : MarkedDecay A e S) :
    SlideCells A e S (MatchedScale K) := by
  intro D hD
  let a := markPower K D
  have ha : 0 < a := by unfold a markPower; positivity
  obtain ⟨b,hb,hmark⟩ := h a ha
  let B := D + a*b
  let J := D*B*20+2
  have hB : a*b ≤ B := Nat.le_add_left _ _
  have hJ : 2 ≤ J := Nat.le_add_left _ _
  have hB' : b ≤ B := (Nat.le_mul_of_pos_left _ ha).trans hB
  refine ⟨B,J,Nat.le_add_right _ _,hJ,?_⟩
  intro L hL k ξ c ε _ hc he
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1 (hmark B hB' J hJ k L ε hL he)
  filter_upwards [tower_grid_small K D J hJ,eventually_ge_atTop (1:ℕ),
    (gridRadius_tendsto K).eventually (eventually_ge_atTop X₀),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (D/c))]
    with t hside ht hX hs
  intro h hpow _ _ hh _ Y _ s i hi P hp u hu
  have hh' : 0 < h := by obtain ⟨m,rfl⟩ := hpow; positivity
  have ht' : 0 < towerSide i h (J-1) := by unfold towerSide; positivity
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hl,hx⟩ := matched_top_log ht s ht' (hside hi₁ hi₂.le hh)
  have hy := (Real.exp_pos _).trans_le s.lower
  have hlarge := (s.large hD.le hX).trans (le_mul_of_one_le_left hy.le
    (show (1:ℝ) ≤ towerSide i h (J-1) by exact_mod_cast ht'))
  have hradX := ((gridRadius_mono K hi₂.le).trans s.lower).trans
    (le_mul_of_one_le_left hy.le (show (1:ℝ) ≤ towerSide i h (J-1) by exact_mod_cast ht'))
  exact hX₀ _ hlarge i u _ (mark_window hB hJ (by unfold J; omega) hi hu hh' hh hl hx)
    hradX P hp.1 (mark_mass hD hc ht hs hi hp hl)

theorem CutModel.top_of_marked (model : CutModel e S) (htop : MarkedDecay A e S) :
    TopCells A e S (MatchedScale K) := model.top_of_slides htop.slides

theorem CutModel.terminal_of_marked (model : CutModel e S)
    (apx : CellCutApproximation A e S) (htop : MarkedDecay A e S) :
    A.MeshTerminalAt e S (MatchedScale K) :=
  model.mesh_terminal apx (model.top_of_marked htop)

end SarnakK.PrimeTransfer
