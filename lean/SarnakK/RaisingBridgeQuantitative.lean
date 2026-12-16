module

public import SarnakK.RaisingBridgeMarkedRate

/-!
# The full matched top estimate with controlled growth

The side and the widths enter only through fixed constants. The
angular width needs no lower bound here, since its role is exhausted
by the lower bound on the reciprocal mass of the actual cell.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

variable {A : BallSupply K} {e : Coordinates K} {S : Set (𝓞 K → ℂ)}

set_option maxHeartbeats 2000000 in
theorem CutModel.tower_top_of_marked (model : CutModel e S) (h : TowerMarkedDecay A e S) :
    TowerTopCells A e S := by
  intro L hL D hD
  let a := markPower K D
  have ha : 0 < a := by unfold a markPower; positivity
  obtain ⟨b,hb,hmark⟩ := h a ha
  let B := D + a*b
  let J := D*B*20+2
  have hB : a*b ≤ B := Nat.le_add_left _ _
  have hJ : 2 ≤ J := Nat.le_add_left _ _
  have hB' : b ≤ B := (Nat.le_mul_of_pos_left _ ha).trans hB
  have hBD : D ≤ B := Nat.le_add_right _ _
  refine ⟨B,J,hBD,hJ,?_⟩
  intro k hk ξ c ε _ hc he bc be
  let W := (2:ℝ)^J*(8*L)
  have hw : 1 < W := by
    have hh := le_mul_of_one_le_left (show 0 ≤ 8*L by linarith)
      (one_le_pow₀ (n := J) (by norm_num : 1 ≤ (2:ℝ)))
    unfold W
    linarith
  obtain ⟨R,C,M,_,_,hs⟩ := model.sliding_rate hw J
  obtain ⟨U,hU,hu⟩ := slide_thresholds K D C M hc he bc be
  let Z := 2*(4*W)
  have hz : 1 < Z := by unfold Z; linarith
  let δ (m : ℕ) := (ε m/2)/(slideLoss e Z+1)
  have hd (m : ℕ) : 0 < δ m := by
    have := slideLoss_nonneg e (zero_lt_one.trans hz)
    have := he m
    unfold δ
    positivity
  obtain ⟨T,hT,ht⟩ := hmark B hB' J hJ Z hz _ (hk.add (TowerBound.const (2*dK)))
    δ hd (slide_inv_bound he be _)
  obtain ⟨_,_,hpieces⟩ := A.dyadic_lower
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.1 hpieces
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.1 ((tower_grid_small K D J hJ).and
    ((bottom_radius K hD B J R).and (matched_index_bound K)))
  refine ⟨_,(hT.add hU).add (TowerBound.const (N₁+N₂+1)),?_⟩
  intro m t hmt h hpow _ _ hh _ Y s i hi P hp F hf u hu'
  change T m + U m + (N₁+N₂+1) ≤ t at hmt
  obtain ⟨hside,hrad,hgrid⟩ := hN₂ t (by omega)
  have hy := s.large hD.le hgrid
  have hU' : (U m:ℝ) ≤ t := by exact_mod_cast (by omega : U m ≤ t)
  have hT' : (T m:ℝ) ≤ t := by exact_mod_cast (by omega : T m ≤ t)
  have hh' : 0 < h := by obtain ⟨n,rfl⟩ := hpow; positivity
  have ht' : 0 < towerSide i h (J-1) := by unfold towerSide; positivity
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hu₁,hu₂⟩ := Finset.mem_Ico.mp hu'
  have hiu := hi₂.trans_le ((Nat.mul_le_mul_right t hBD).trans hu₁)
  obtain ⟨hl,hx⟩ := matched_top_log (by omega : 1 ≤ t) s ht' (hside hi₁ hi₂.le hh)
  have hlarge := (hT'.trans hy).trans (le_mul_of_one_le_left
    ((Nat.cast_nonneg t).trans hy) (show (1:ℝ) ≤ towerSide i h (J-1) by exact_mod_cast ht'))
  have hwin := mark_window hB hJ (by unfold J; omega) hi hu' hh' hh hl hx
  have hmass := mark_mass hD (hc m) (by omega : 1 ≤ t) ((hu m).1.trans hU') hi hp hl
  have hradX := ((gridRadius_mono K hi₂.le).trans s.lower).trans
    (le_mul_of_one_le_left ((Nat.cast_nonneg t).trans hy)
      (show (1:ℝ) ≤ towerSide i h (J-1) by exact_mod_cast ht'))
  have hslide := ht m _ hlarge i u _ hwin hradX P hp.1 hmass
  obtain ⟨hR,hr⟩ := hrad s.lower ht' hi₂.le hu₂.le
  exact hs (he m) hR ((hu m).2.trans (hU'.trans hy)) ht' hiu hp
    (hN₁ u (by omega)).1 hr hslide F hf

end SarnakK.PrimeTransfer
