module

public import SarnakK.RaisingBridgeTileNoise
public import SarnakK.TowerCover

/-!
# A controlled threshold for the primary envelope

The alphabet and all cut words vary with the stage. The threshold
in the primary index is chosen before the subset of prime labels.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Ordered

variable {P : Finset (𝓞 K)} {A : BallSupply K} {a b B J i u H : ℕ} {X : ℝ}

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)}
    {k : ℕ → ℕ} {η : ℕ → ℝ}

theorem inv_divide_rate {R : ℝ} (hη : ∀ m, 0 < η m)
    (ht : RealTowerBound (fun m => (η m)⁻¹)) :
    RealTowerBound (fun m => (η m/R)⁻¹) := by
  refine ((RealTowerBound.const R).mul ht (fun m => (inv_pos.mpr (hη m)).le)).mono ?_
  intro m
  rw [inv_div,div_eq_mul_inv]

set_option maxHeartbeats 1200000 in
theorem CutModel.primary_envelope (model : CutModel e S) (A : BallSupply K) (a : ℕ)
    (hJ : 0 < J) (hk : TowerBound k) (hη : ∀ m, 0 < η m)
    (ht : RealTowerBound (fun m => (η m)⁻¹)) :
    TowerEventually (fun m i => ∀ {b B u H : ℕ} {X : ℝ}, 1 < Real.log X →
      MarkedWindow a b B J i u H X → ∀ P ⊆ A.T (2^i),
      1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ [_inst : ∀ p : ↥P, Fintype (𝓞 K ⧸ (principalRow P p)^J)],
        PeriodEnvelope e S (k m) (2^i) P J (η m)) := by
  obtain ⟨C,hC,hrow⟩ := row_bound e
  have hd (m) : 0 < η m / 16 := div_pos (hη m) (by norm_num)
  obtain ⟨r,hr,hcover⟩ := model.cover_rate hk hd (inv_divide_rate (R := 16) hη ht)
  have hr' : TowerEventually (fun m i => r m ≤ i) := ⟨r,hr,fun _ _ h => h⟩
  have hcost := TowerEventually.index ((RealTowerBound.const (16*((J:ℝ)+2))).mul ht
    (fun m => (inv_pos.mpr (hη m)).le))
  have hfixed := TowerEventually.of_fixed ((tile_variance K a J C).and (primary_bounds A))
  apply (hcover.and (hr'.and (hcost.and hfixed))).mono
  rintro m i ⟨hnet,hri,hc,⟨hv,ht'⟩,hsize⟩ b B u H X hx hw P hp hm inst
  obtain ⟨D,hd',hcard,⟨net⟩⟩ := hnet (2^i) Nat.lt_two_pow_self.le
  let _ := hd'
  obtain ⟨hne,hpm⟩ := hw.primary_mass hx hp hm
  obtain ⟨hm₁,hn⟩ := hsize P hp
  let s := (i:ℝ)+1
  have hs : 1 ≤ s := by unfold s; simp
  have hs' := zero_lt_one.trans_le hs
  have he := tile_loss hs hv hn (tile_entropy hri hcard) ht' hm₁ (hη m)
    (J := J) (hc.trans (le_add_of_nonneg_right zero_le_one))
  have hh : 0 < (2:ℕ)^i := by positivity
  refine period_envelope (primary_prime hp) hne (primary_coprime hp) hJ model.unit hC.le
    hh (hrow _ hh A P hp) hs' (W := tileHeight a J s) ?_
    (by positivity : 0 < s^3) he.1 net (hd m).le he.2
  rw [div_eq_mul_inv]
  exact pow_le_pow_left₀ (mul_nonneg hs'.le (inv_nonneg.mpr
    (realMass_pos hne (primary_prime hp)).le)) (mul_le_mul_of_nonneg_left hpm hs'.le) J

end SarnakK.PrimeTransfer
