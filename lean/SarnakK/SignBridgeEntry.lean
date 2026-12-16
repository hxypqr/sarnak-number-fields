module

public import SarnakK.SignBridgeDamp
public import SarnakK.SignBridgeAlign
public import SarnakK.SignBridgeProgram

/-!
# A starting word for the mesh descent

After compensating the mass at each tile, the entire initial
function lies in the clipped mesh at a bounded cost independent
of the phases and the two length parameters.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {L Y C δ M : ℝ} {H : ℕ}
    {S : Set (𝓞 K → ℂ)} {A : Finset (𝓞 K)} {z : ModRing K H}

variable {I : Type} [Fintype I]

theorem initial_cell (χ : I ↪ 𝓞 K) (f : I → ℝ) (hh : 0 < H)
    (h0 : (0:𝓞 K) ∉ cells e L Y H)
    (y : GridSet K L Y) (v : ↥(cube e H)) :
    initial χ (cells e L Y H) (damp χ (cells e L Y H) (damping e H δ) f)
        ((H : 𝓞 K)*y.val+v.val) =
      (OrdinaryLaw.mass ((H : 𝓞 K)*y.val) / (1+δ) / Fintype.card I) •
        broadcast χ f ((H : 𝓞 K)*y.val+v.val) := by
  have hn : (H : 𝓞 K)*y.val + v.val ≠ 0 := fun h => h0 (h ▸ cell_at y v)
  rw [initial_damp _ _ _ _ (cell_at y v),damping_at hh y v,← mul_div_assoc,
    mul_left_comm,mul_inv_cancel₀ (OrdinaryLaw.mass_pos hn).ne',mul_one]

def openingCost (e : Coordinates K) (M : ℝ) : ℝ := 1 + M*entryCost e

theorem opening_pos (e : Coordinates K) (hM : 0 < M) : 0 < openingCost e M := by
  unfold openingCost entryCost
  positivity

def opening (e : Coordinates K) (hh : 0 < H) (A : Finset (𝓞 K)) (z : ModRing K H)
    (L Y δ : ℝ) (F : ↥(alignedClass H A z) × ↥(cube e H) → ℝ) : 𝓞 K → ℂ :=
  let χ := address e hh A z
  initial χ (cells e L Y H) (damp χ (cells e L Y H) (damping e H δ) F)

set_option maxHeartbeats 1100000 in
theorem opening_cost (G : AnnulusGrid e L Y H C δ)
    (hs : AffineStable S) (hM : 0 < M) (hn : (alignedClass H A z).Nonempty)
    (h0 : (0:𝓞 K) ∉ cells e L Y H)
    (hsize : InitialSize e H A (cells e L Y H) M)
    {k : ℕ} (F : ↥(alignedClass H A z) × ↥(cube e H) → ℝ)
    (hf : ∀ j, (fun i : ↥(cube e H) => ((F (j,i) : ℝ):ℂ)) ∈ cutWords e S k H) :
    WaveCost (cutMesh e S (k+2*dK) L Y H) (openingCost e M) (opening e G.side A z L Y δ F) := by
  have hh := G.side
  have hz : (0:𝓞 K) ∈ cube e H :=
    (mem_cube_coords _ _ _).mpr fun i => by simp [hh]
  let _ := hn.to_subtype
  let _ : Nonempty ↥(cube e H) := ⟨⟨_,hz⟩⟩
  let n := Fintype.card (↥(alignedClass H A z) × ↥(cube e H))
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine patch_cost G (opening_pos e hM) ?_ ?_
  · intro x hx
    have hx' : x ∈ cells e L Y H := by
      by_contra ht
      exact hx (by simp [opening,initial,ht])
    obtain ⟨⟨y,v⟩,_,he⟩ := Finset.mem_image.mp hx'
    exact ⟨y,v,he⟩
  intro y
  let b := OrdinaryLaw.mass ((H : 𝓞 K)*y.val) / (1+δ) / n
  have he : (H : 𝓞 K)*y.val ∈ cells e L Y H := by
    simpa only [add_zero] using cell_at y (⟨0,hz⟩ : ↥(cube e H))
  have hd := G.error
  have hb : |b| ≤ M := by
    rw [abs_of_nonneg (by unfold b OrdinaryLaw.mass; positivity : 0 ≤ b)]
    exact (div_le_iff₀ hn').mpr ((div_le_self (by unfold OrdinaryLaw.mass; positivity)
      (le_add_of_nonneg_right hd)).trans (hsize z _ he))
  have hc : |b| * entryCost e ≤ openingCost e M :=
    (mul_le_mul_of_nonneg_right hb (by unfold entryCost; positivity)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hl := ((aligned_cost hs G.side F hf ((H : 𝓞 K)*y.val)).scale b).increase hc
  simpa only [opening,initial_cell _ _ G.side h0,Pi.smul_def,b,n] using hl

end SarnakK.WeightedDescent.Harmonic
