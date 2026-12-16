module

public import SarnakK.SignBridgeBroadcast
public import SarnakK.RaisingBridgeSliding

/-!
# Displacing the starting residue class

Reading an aligned class from the unshifted integer lattice incurs
only the bounded number of tiles meeting a side-length displacement.
The affine shift adds at most two cuts per coordinate.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)}
    {k H : ℕ} {A : Finset (𝓞 K)} {z : ModRing K H}

def entryCost (e : Coordinates K) : ℝ := ((tiles e (1+1)).card : ℝ)

theorem aligned_cost (hs : AffineStable S) (hh : 0 < H)
    (F : ↥(alignedClass H A z) × ↥(cube e H) → ℝ)
    (hf : ∀ j, (fun i : ↥(cube e H) => ((F (j,i) : ℝ):ℂ)) ∈ cutWords e S k H)
    (n : 𝓞 K) :
    WaveCost (cutWords e S (k+2*dK) H) (entryCost e)
      (fun i => broadcast (address e hh A z) F (n+i.val)) := by
  obtain ⟨w,hw⟩ := (cube_reduction_bijective e hh).2 z
  change reduceMod K H w.val = z at hw
  let X (m : 𝓞 K) := broadcast (address e hh A z) F (w.val + m)
  have hread (y : 𝓞 K) : SignedAtom (cutWords e S k H)
      (fun v : ↥(cube e H) => X ((H : 𝓞 K)*y+v.val)) := by
    have hy : reduceMod K H (w.val + (H : 𝓞 K)*y) = z := by
      rw [map_add,hw,show reduceMod K H ((H : 𝓞 K)*y) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)),
        add_zero]
    simpa only [X,add_assoc] using broadcast_read hh F _ hy hf
  have hd (v : ↥(cube e H)) :
      (1 : 𝓞 K) * v.val ∈ centredBox e (1*(H:ℝ)) := by
    rw [one_mul,one_mul,mem_centredBox,Nat.floor_natCast]
    intro i
    have ht := (mem_cube_coords e _ _).mp v.property i
    omega
  have hc := sliding_read_cost hs hh zero_le_one (n-w.val) 1 hd hread
  simpa only [X,one_mul,← add_assoc,add_sub_cancel,add_sub_cancel_left,
    add_sub_cancel_right,entryCost,show w.val + (n-w.val) = n by abel] using hc

end SarnakK.WeightedDescent.Harmonic
