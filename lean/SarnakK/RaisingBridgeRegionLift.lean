module

public import SarnakK.RaisingBridgeRegionPull

/-!
# Raising between selected regions of a common ambient annulus

The total scale can only decrease on restriction. The density bound
loses a single reciprocal factor in the retained mass. The prime
push and the returned approximation both use the selected sites.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open OrdinaryLaw

variable {e : Coordinates K} {I J P : Finset (𝓞 K)} {h n m k : ℕ}
    [∀ d, Fintype (PrimeAlphabet P d)]
    {L Y C δ ρ M A D Z : ℝ}
    (G : RegionGrid e J L Y h C δ ρ) (G' : RegionGrid e I L Y (n*h) C δ ρ)
    {S : Set (𝓞 K → ℂ)} {a H R t ε η θ B₀ W : ℝ} {T : Type} [Fintype T]

set_option maxHeartbeats 2400000 in
theorem RegionGrid.lift (model : CutModel e S)
    (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hsize : ∀ p ∈ P, ∀ q ∈ P, OrdinaryLaw.mass q ≤ 2 * OrdinaryLaw.mass p)
    (h₂ : P ⊆ annulus K 2 n)
    (hs : ∀ j v, G.full.toGrid.site j v ∈ annulus K (4*L) (h*Y))
    (hmass : harmonicMoment (annulus K (8*L) (h*Y/n)) (fun _ => 1) ≤ R^2)
    (hgrid : (1+δ)*C ≤ R^2)
    (hM : 0 ≤ M) (hZ : 0 < Z) (hθ : 0 < θ)
    (hdiam : ∀ d : ↥P, ∀ v w : ↥(cube e (n*h)), d.val ∣ v.val - w.val →
      quotient d.val (v.val - w.val) ∈ centredBox e (M*h))
    (hpush : ∀ d : ↥P, ∀ j u, ∃ x v, G'.toGrid.site x v = d.val * G.toGrid.site j u)
    (hct : BlockCounts (cubeClasses e P (n*h)) A D)
    (hd : ProductDensity (fun x : GridSet K L Y => gridProb x)
      (fun d : ↥P => fun x => latticeClass d.val (-(((n*h : ℕ) : 𝓞 K)*x.val)))
      (uniformResidue (PrimeAlphabet P)) Z)
    (net : SignedCover (cutWords e S k h) T η)
    (ha : 0 < a) (ha' : a ≤ H) (hH : H ≤ B₀)
    (hB : ∀ d : ↥P, OrdinaryLaw.mass d.val * H ≤ B₀)
    (hm : 0 < m) (he : 0 < η) (he' : η ≤ 4)
    (hlen : 32 * Real.log (4 * (cube e h).card) ≤ (m : ℝ) * η^2)
    (hr : (a * (η + 2*η) * R)^2 ≤ ε^2)
    (hpieces : ((tiles e (M+1)).card : ℝ) * a ≤ H)
    (hapx : CutApproximation e S (k+2*dK) (k+2*dK) P (n*h) t)
    (ht : R^2 * (H^2*t) ≤ ε^2) (ht₀ : 0 ≤ t)
    (hbudget : samplingBudget G'.scale δ B₀ H R A D (Z/ρ) (2/P.card) θ
      (∑ d : ↥P, primeWeight P d.val * tableCost e h M (Fin m → T) d) P.card ε)
    (hW : H * R ≤ W) (hR : 0 < R)
    {X : 𝓞 K → ℂ} (hX : WaveCost (regionCut e S k J h) a X) :
    ∃ X' : 𝓞 K → ℂ, WaveCost (regionCut e S (k+2*dK) I (n*h)) H X' ∧
      Nonempty (RoundedLift P X X' ε W) := by
  let _ : Nonempty ↥(cube e h) := ⟨⟨position e h 0,tile_position e G.full.side 0⟩⟩
  let _ : Nonempty ↥(cube e (n*h)) := ⟨⟨position e (n*h) 0,tile_position e G'.full.side 0⟩⟩
  have hδ := add_nonneg zero_le_one G.full.error
  have hlo := (mul_le_mul_of_nonneg_left G.scale_upper hδ).trans hgrid
  have hhi := (mul_le_mul_of_nonneg_left G'.scale_upper hδ).trans hgrid
  have hu := cutWords_unit (e := e) (k := k) (h := h) model.unit
  have hv := cutWords_unit (e := e) (k := k+2*dK) (h := n*h) model.unit
  obtain ⟨S₀⟩ := G.toGrid.window G.prob_pos G.prob_sum hlo hu
  obtain ⟨S₁⟩ := G'.toGrid.window G'.prob_pos G'.prob_sum hhi hv
  obtain ⟨U,⟨S₂⟩,h₀⟩ :=
    G.full.preimage_window (Nat.pos_of_mul_pos_right G'.full.side) h₂ hs hmass hu
  have hs₀ (j v) : G.toGrid.site j v = 0 + h • j.val + v.val := by
    rw [zero_add,nsmul_eq_mul]
    rfl
  unfold regionCut at hX ⊢
  rw [← G.words_eq] at hX
  rw [← G'.words_eq]
  obtain ⟨E,⟨Q⟩⟩ := waveSample_of_tables e G.full.side 0
    (fun x : ↥I => ((n*h : ℕ) : 𝓞 K)*x.val) (cubePoints e (n*h))
    G'.prob G'.prob_pos G'.prob_sum hne hp G.toGrid G'.toGrid S₁ (Set.Subset.refl _)
    model.cut_active hM hs₀ (fun _ _ => rfl) hdiam hpush hct (div_pos hZ G'.pos)
    (G'.density hZ.le hd) (by positivity)
    (fun d => primeWeight_card hne hp hsize d.val d.property) hθ net hu ha ha' hH hB
    hm he he' he.le hlen hr (rowAtoms e P M G.full.side (n*h) (cutWords e S k h))
    (fun _ _ v j b hb => .atom ⟨v,j,b,hb,rfl⟩) zero_le_one (by rwa [one_mul])
    (hapx.rows model.affine G.full.side M)
    ((mul_le_mul_of_nonneg_right hhi (by positivity)).trans ht) hbudget hX
  exact ⟨Q.C,Q.output,Q.lift hne hp hsize S₀ S₂
    (fun p hp F hF => h₀ p hp F (G.words_sub hF)) hX ha'
    (pow_le_pow_left₀ (mul_pos (ha.trans_le ha') hR).le hW _)⟩

end SarnakK.PrimeTransfer
