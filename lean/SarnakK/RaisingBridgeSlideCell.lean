module

public import SarnakK.RaisingBridgeSlidePair
public import SarnakK.RaisingBridgeBoundPair
public import SarnakK.RaisingBridgeShift

/-!
# From a local unweighted marked estimate to a top mesh

The threshold for the final unmarked annulus and the required
local tolerance depend only on the geometry, the number of marks,
and the target error. They are independent of the prime cell.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)}

set_option maxHeartbeats 1400000 in
theorem CutModel.sliding_rate (model : CutModel e S) {L : ℝ} (hL : 1 < L) (J : ℕ) :
    ∃ T C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ {ε : ℝ}, 0 < ε →
    ∀ {Y : ℝ} {h k i u : ℕ} {A : BallSupply K}
      {P : Finset (𝓞 K)} {ξ c : ℝ},
      T ≤ Y → C*(1+2^dK*((ε/2)/B^2)⁻¹) ≤ Y → 0 < h → i < u →
      A.Cell i ξ c P → (A.T (2^u)).Nonempty →
      T ≤ h*Y/((2^i : ℕ) : ℝ)^J/((2^u : ℕ) : ℝ) →
      SlideBound e S (k+2*dK) (level P (orderedMass (A.T (2^u)) 1) J)
        (2*(4*L)) (h*Y) h ((ε/2)/(slideLoss e (2*(4*L))+1)) →
      ∀ F ∈ cutMesh e S k L Y h, |totalPair P (A.T (2^u)) J F| ≤ ε := by
  have hl := zero_lt_one.trans hL
  let W := 2*(4*L)
  have hw : 0 < W := by unfold W; positivity
  have hl' : 1 < 4*(2^J*(2*L)) := by
    have hu := le_mul_of_one_le_left (show 0 ≤ 2*L by positivity)
      (one_le_pow₀ (n := J) (by norm_num : 1 ≤ (2:ℝ)))
    linarith
  obtain ⟨B,hB,hbottom⟩ := annulus_harmonic_bound e hl'
  obtain ⟨C,hC,hv⟩ := sliding_variation_rate e (show 1 < 4*L by linarith)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hbottom.and ((grid_sites_inside e hL).and
    (eventually_gt_atTop (0:ℝ))))
  refine ⟨T,C,B,hC,hB,?_⟩
  intro ε hε Y h k i u A P ξ c hY hY' hh hi hp hu hx hb F hF
  let r := (ε/2)/B^2
  have hr : 0 < r := by unfold r; positivity
  let δ := (ε/2)/(slideLoss e W+1)
  have hh₀ := slideLoss_nonneg e hw
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨hsite,hy⟩ := (hT _ hY).2
  have hvar := hv hr hY'
  have hX : 0 < h*Y := by positivity
  have hs (x : 𝓞 K) (hn : F x ≠ 0) : x ∈ annulus K (4*L) (h*Y) := by
    obtain ⟨y,v,rfl⟩ := hF.1 x hn
    exact hsite h hh y v
  have hm (x : 𝓞 K) (hn : F x ≠ 0) : 0 < OrdinaryLaw.mass x :=
    lt_of_lt_of_le (by positivity) (annular_mass (by positivity) hX (hs _ hn)).1
  have hunit (x : 𝓞 K) (hn : F x ≠ 0) : ‖F x‖ ≤ 1 := by
    obtain ⟨y,v,rfl⟩ := hF.1 x hn
    exact (hF.2 y.val).unit_bound (cutWords_unit model.unit) v
  have hrem (v : 𝓞 K) (hv' : v ∈ cube e h) :
      |totalPair P (A.T (2^u)) J (F-freezeAt v F)| ≤ ε/2 := by
    have hout : ∀ x ∉ annulus K (2*(2*L)) (h*Y), (F-freezeAt v F) x = 0 := by
      rw [← mul_assoc,show (2:ℝ)*2=4 by norm_num]
      intro x hx
      have hz : F x = 0 := Classical.byContradiction fun hn => hx (hs _ hn)
      simp [freezeAt,hz]
    have hf : ∀ x, ‖(F-freezeAt v F) x‖ ≤ r := by
      intro x
      by_cases hz : F x = 0
      · simpa only [Pi.sub_apply,hz,freezeAt,smul_zero,sub_zero,norm_zero] using hr.le
      have hd' := (hvar h hh x (hs x hz) v hv').2
      have he (a : ℝ) : F x - a • F x = (1-a) • F x := by rw [sub_smul,one_smul]
      rw [Pi.sub_apply,freezeAt,he]
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hunit x hz)).trans hd'
    refine (cell_pair_bound hp hi hu J (by positivity) hr hout hf).trans ?_
    exact (mul_le_mul_of_nonneg_left (hT _ hx).1 hr.le).trans_eq
      (div_mul_cancel₀ _ (by positivity : B^2 ≠ 0))
  refine (slide_pair hb model.affine hh hw hX hF hm
    (fun x hn v hmem => (hvar h hh x (hs x hn) v hmem).1) hrem).trans ?_
  have he : slideLoss e W * δ ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity : slideLoss e W+1 ≠ 0)
  change ε/2 + slideLoss e W * δ ≤ ε
  linarith only [he]

theorem CutModel.sliding (model : CutModel e S) {L ε : ℝ} (hL : 1 < L) (hε : 0 < ε)
    (J : ℕ) :
    ∃ T δ : ℝ, 0 < δ ∧ ∀ {Y : ℝ} {h k i u : ℕ} {A : BallSupply K}
      {P : Finset (𝓞 K)} {ξ c : ℝ},
      T ≤ Y → 0 < h → i < u → A.Cell i ξ c P → (A.T (2^u)).Nonempty →
      T ≤ h*Y/((2^i : ℕ) : ℝ)^J/((2^u : ℕ) : ℝ) →
      SlideBound e S (k+2*dK) (level P (orderedMass (A.T (2^u)) 1) J)
        (2*(4*L)) (h*Y) h δ →
      ∀ F ∈ cutMesh e S k L Y h, |totalPair P (A.T (2^u)) J F| ≤ ε := by
  obtain ⟨T,C,B,_,_,hs⟩ := model.sliding_rate hL J
  let R := C*(1+2^dK*((ε/2)/B^2)⁻¹)
  have hl := zero_lt_one.trans hL
  have hn := slideLoss_nonneg e (show 0 < 2*(4*L) by positivity)
  refine ⟨max T R,(ε/2)/(slideLoss e (2*(4*L))+1),by positivity,?_⟩
  intro Y h k i u A P ξ c hY hh hi hp hu hx
  exact hs hε (max_le_iff.mp hY).1 (max_le_iff.mp hY).2 hh hi hp hu (max_le_iff.mp hx).1

end SarnakK.PrimeTransfer
