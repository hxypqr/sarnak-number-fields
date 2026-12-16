module

public import SarnakK.RaisingBridgeRegionFrame
public import SarnakK.RaisingBridgeCellBands

/-!
# A uniform lift on cells between arbitrary filled regions

The constants are independent of the dyadic index, word complexity,
selected cell, mesh and desired accuracy. A smaller cell mass affects
the threshold but neither the cost factor nor the energy bound.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke OrdinaryLaw

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)}

set_option maxHeartbeats 2200000 in
theorem CutModel.region_raise (model : CutModel e S) (A : BallSupply K)
    {L b : ℝ} (hL : 1 < L) (hb : 0 < b) :
    ∃ C₀ R : ℝ, 1 ≤ C₀ ∧ 0 < R ∧ ∀ {a H G ε c B : ℝ},
    0 < a → C₀*a ≤ H → H*R ≤ G → 0 < ε → 0 < c → 0 ≤ B →
    ∃ t : ℝ, 0 < t ∧ ∀ k : ℕ, ∀ᶠ i : ℕ in atTop,
      ∀ {P J I : Finset (𝓞 K)} {h : ℕ} {Y ξ : ℝ},
      (∃ m : ℕ, h = 2^m) → ((i:ℝ)+1)^7 ≤ h → Real.log h ≤ B*((i:ℝ)+1) →
      gridRadius K i ≤ Y → A.Cell i ξ c P → Filled J L Y b → Filled I L Y b →
      (∀ p ∈ P, ∀ x, onMesh e J h x → onMesh e I (2^i*h) (p*x)) →
      CutApproximation e S (k+2*dK) (k+2*dK) P (2^i*h) t →
      ∀ X : 𝓞 K → ℂ, WaveCost (regionCut e S k J h) a X →
      ∃ X' : 𝓞 K → ℂ, WaveCost (regionCut e S (k+2*dK) I (2^i*h)) H X' ∧
        Nonempty (RoundedLift P X X' ε G) := by
  obtain ⟨C,E,ρ,M,D,Z,R,hE,hρ,hM,hD,hZ,hR,hframe⟩ := region_frames e hL hb
  let u := ((tiles e (M+1)).card : ℝ)
  have hu : 0 ≤ u := Nat.cast_nonneg _
  refine ⟨1+u,R,le_add_of_nonneg_right hu,hR,?_⟩
  intro a H G ε c B ha hH hG he hc hB
  have ha' : a ≤ H := (le_mul_of_one_le_left ha.le (le_add_of_nonneg_right hu)).trans hH
  have hpieces : u*a ≤ H :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ha.le).trans hH
  have hH' := ha.trans_le ha'
  obtain ⟨η,t,hη,hη',ht,hr,ht'⟩ := accuracy_parameters ha hH' hR he
  obtain ⟨V,hV,hband⟩ := cell_bands A hc
  refine ⟨t,ht,?_⟩
  intro k
  obtain ⟨r,hcover⟩ := model.cover k
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.1 (hcover hη)
  have hparam := table_parameters e r M R (S := C) hB hD.le (div_pos hZ hρ)
    hV.le hE.le hH'.le he hη
  filter_upwards [hband,hframe,hparam,gridRadius_power K (2*dK+1),eventually_ge_atTop m₀]
    with i hband' hf hpar hy hi
  intro P J I h Y ξ hpow hh hlog hY hcell hj hI hp hapx X hX
  have hh' : 0 < h := by obtain ⟨m,rfl⟩ := hpow; positivity
  have him : (i:ℝ)+1 ≤ h := (le_self_pow₀
    (le_add_of_nonneg_left (Nat.cast_nonneg i)) (by decide : 7 ≠ 0)).trans hh
  have hmh : m₀ ≤ h := hi.trans (Nat.cast_le.mp ((le_add_of_nonneg_right zero_le_one).trans him))
  obtain ⟨T,hT,hcard,⟨net⟩⟩ := hm₀ h hmh
  let _ : Nonempty T := ⟨(net.cover 0 (Or.inl rfl)).choose⟩
  have band := hband' hcell hpow hY
  have F := hf hh' hY band hj hI
  obtain ⟨m,θ,B₀,hm,hθ,hlen,hB₀,hB₀',hsamp⟩ := hpar hh' hh hlog hcard band.ne
    band.prime band.narrow band.size (hy.trans hY) F.hi.toGrid.scale F.hi.scale_upper
  obtain ⟨iP⟩ := primeAlphabetFintype band.prime
  exact F.lo.lift F.hi model band.ne band.prime band.comparable band.narrow F.sites F.preimage
    F.bound hM.le hZ hθ F.diameter
    (fun d j v => hp d.val d.property _ ⟨j,v,rfl⟩) F.counts F.density net ha ha'
    hB₀ hB₀' hm hη hη' hlen hr hpieces hapx ht' ht.le hsamp hG hR hX

end SarnakK.PrimeTransfer
