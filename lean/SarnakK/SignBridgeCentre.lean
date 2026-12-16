module

public import SarnakK.SignBridgeTerminal
public import SarnakK.SignBridgeResult

/-!
# Eliminating the arithmetic sign hypothesis

The two analytic inputs are the single-cube approximation for
the clipped family and unweighted short-box decay for its longer
restrictions. The finite, marked estimate follows for every supply
and every centred window.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke PrimeClasses Topology

variable {e : Coordinates K} {W : ℕ → Set (ℤ → ℂ)} {r : ℕ}
    {S : Set (𝓞 K → ℂ)} {B : ℝ}

set_option maxHeartbeats 3200000 in
theorem cut_centre (model : CutModel e S) (hr : RealWords S) (apx : BandApproximation e S)
    (hm : MitsuiBalls K) (Q : BallSupply K) (hb : 0 < B)
    (hsrc : realParts (sourceWaves K (W r)) ⊆ S)
    (hs : ∀ φ ∈ pulledTests e W r, ∀ x, ‖φ x‖ ≤ 1) (hd : MaximalTestDecay e (clipped S)) :
    CentreBound e Q (pulledTests e W r) B := by
  intro η hη
  let δ := (η/4)/2^dK
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨L,hL,htail⟩ := ((eventually_gt_atTop (1:ℝ)).and
    (omitted_bound e Q hb (show 0 < 2*δ by positivity))).exists
  have h₂ : 1 < 2*L := by linarith
  obtain ⟨M₀,hM₀,hrow⟩ := cut_routes model hr apx hm Q h₂
  let M := max M₀ ((4*(2*L) / (B/2))^dK)
  have hM : 0 < M := hM₀.trans_le (le_max_left _ _)
  obtain ⟨m,ε,he⟩ := budget_exists hM hδ
  obtain ⟨j,d,c,C,b,U,hc,hC,hb',hr'⟩ := hrow (M := M) (le_max_left _ _) m ε he.precision
  obtain ⟨D,hD,hg⟩ := Q.four_gram U e d hb' hM (div_pos (half_pos he.precision) hC)
  let R := 2*(2*(2*L))
  have hR : 1 < R := by unfold R; linarith
  have hmax := regularLocal_of_shortBoxDecay (hd j (2*(4*R)) (by linarith only [hR]))
  have hlong := longScore_bound e (clipped S j) hR hc he.precision hmax Q.T
    (eventually_atTop.mpr Q.nonempty_tail)
    (fun P p hp => ⟨(Q.bounds P p hp).1,(Q.bounds P p hp).2.2⟩)
    (fun P hp _ p ht _ hmul => dyadic_mem_annulus_of_mul hp (zero_lt_one.trans hR)
      (Q.scaled P p ht) hmul) long_side
  obtain ⟨G,hG,hw⟩ := markAt_mean_larger e Q
  have hG' := zero_lt_one.trans_le hG
  let ρ := δ/(8*G)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : 2*ρ*G ≤ δ/4 := le_of_eq (by unfold ρ; field_simp; ring)
  obtain ⟨C₀,_,hgrid⟩ := annulus_grid e h₂
  filter_upwards [htail,hg,hr' D hD,hlong,hw,eventually_gt_atTop (0:ℕ)]
    with P ht hg' hp hl hw' hP
  obtain ⟨Z,hz⟩ := hp
  obtain ⟨V,hV,hgram⟩ := hg' (bandIndex P) le_rfl (gramShift P) (gramShift_mem P) Z
  have hshift : Tendsto (fun X : ℝ => 2^bandIndex P*X) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have hh := hP.trans_le (paddedSide_ge P)
  have hsize := initial_size e hb (by linarith only [h₂] : 0 < 4*(2*L))
    (show (4*(2*L)/(B/2))^dK ≤ M from le_max_right _ _) hP hh
  filter_upwards [ht,hgram,hz V hV,hshift.eventually hl,upper_centres e hb hP,hsize,
    (top_clock hP).eventually (hgrid ρ hρ),(top_clock hP).eventually (grid_sites_inside e h₂),
    eventually_gt_atTop 0] with X htx hsel hprog hscore hu' hsize' hG₀ hsites hx φ hφ
  have hsub := cells_inside (hsites (paddedSide P) hh)
  rw [clock_eq hP] at hsub
  have hzero : (0:𝓞 K) ∉ cells e (2*L) ((P:ℝ)*X / paddedSide P) (paddedSide P) :=
    fun h => zero_outside (by linarith only [h₂]) (by positivity) (hsub h)
  have hsum := hprog.total hsel he hC hscore (hG₀ _ hh) (zero_lt_one.trans h₂) hzero
    (fun z n hn => hsize' z n (hsub hn)) (hw' _ (paddedSide_ge P)) hρ' model.affine hsrc hs φ hφ
  rw [clock_eq hP] at hsum
  refine (Finset.sum_le_sum (fun n _ => markedSignSum_pad e (Q.T P) hP n (φ n))).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hsum.trans (add_le_add
    (mul_le_mul_of_nonneg_right hu' hδ.le) htx)) (by positivity : (0:ℝ) ≤ 2^dK)).trans_eq ?_
  unfold δ
  field_simp
  ring

end SarnakK.WeightedDescent.Harmonic
