module

public import SarnakK.RaisingBridgeBoxError
public import SarnakK.RaisingBridgeBoxPacking
public import SarnakK.RaisingBridgeBoxRoom
public import SarnakK.ShortTransfer

/-!
# Uniform local windows from separated polyhedral pieces

The shift range is a fixed fraction of the outer scale. The number of
half spaces occurs only as a linear factor in the boundary estimate.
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

set_option maxHeartbeats 1300000 in
theorem local_windows (e : Coordinates K) {L B c : ℝ} (hL : 1 < L)
    (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ {X H : ℝ}, 1 ≤ H → H ≤ δ*X →
      ∀ {ι : Type} [Fintype ι] {k : ℕ} {x : ι → 𝓞 K} {I : ι → Set (𝓞 K)},
      CutWindows e x I L X H B c k → LocalWindows I L X H (C*(k+1)) := by
  obtain ⟨D,hD,hd⟩ := cut_windows_boundary e hB
  obtain ⟨δ,hδ,hi⟩ := centred_inside e hL (by positivity : 0 < B+c)
  obtain ⟨A,hA,ha⟩ := annulus_card_bound e (2*L) (by linarith)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (ha.and (eventually_gt_atTop (0:ℝ)))
  let t := max T 1
  let O := (2*(B+c)+1)^dK / (c/2)^dK
  let P := A / (c/2)^dK
  have hO : 0 < O := by unfold O; positivity
  have hP : 0 < P := by unfold P; positivity
  have ht : 0 < t := zero_lt_one.trans_le (le_max_right _ _)
  have hp : 0 < min δ t⁻¹ := by positivity
  refine ⟨O+D*P,min δ t⁻¹,by positivity,hp,?_⟩
  intro X H hH hx ι inst k x I w
  have hh := zero_lt_one.trans_le hH
  have hX : 0 < X := pos_of_mul_pos_right (hh.trans_le hx) hp.le
  have hle : H ≤ δ*X := hx.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hX.le)
  have hx' : t ≤ X := by
    have h := hH.trans (hx.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hX.le))
    rwa [inv_mul_eq_div,le_div_iff₀ ht,one_mul] at h
  have hin := hi X H hX hh hle
  have hcount : (Fintype.card ι:ℝ)*H^dK ≤ P*X^dK := by
    have ht' (i : ι) (_ : i ∈ Finset.univ) (v) (hv : v ∈ cube e (⌊c/2*H⌋₊+1)) :
        x i + v ∈ annulus K (2*L) X := by
      refine hin _ (w.centre i) _ ?_
      rw [add_sub_cancel_left,box_le_iff e (by positivity)]
      exact fun j => (short_cube_le e hv (by positivity) j).trans
        (mul_le_mul_of_nonneg_right (by linarith) hh.le)
    have hw := w.pack hc hh Finset.univ (annulus K (2*L) X) ht'
    rw [Finset.card_univ] at hw
    unfold P
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact hw.trans (hT X ((le_max_left _ _).trans hx')).1
  refine ⟨?_,?_,?_⟩
  · intro i n hn
    refine hin _ (w.centre i) _ ?_
    rw [box_le_iff e (by positivity)]
    exact fun j => ((box_le_iff e (by positivity) _).mp (w.sites i n hn) j).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc.le) hh.le)
  · intro n
    refine (w.overlap hc hB hH n).trans (le_trans ?_ (le_mul_of_one_le_right
      (show 0 ≤ O+D*P by positivity) (by simp)))
    exact le_add_of_nonneg_right (by positivity)
  intro η hη hη'
  obtain ⟨E,hE,hs⟩ := hd hH hη hη' w
  refine ⟨E,hE.trans ?_,hs⟩
  refine (mul_le_mul_of_nonneg_left hcount (by positivity)).trans ?_
  calc
    _ = D*P*k*(η+H⁻¹)*X^dK := by ring
    _ ≤ _ := by
      gcongr
      · exact le_add_of_nonneg_left hO.le
      · exact le_add_of_nonneg_right zero_le_one

end SarnakK.PrimeTransfer
