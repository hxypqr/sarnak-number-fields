module

public import SarnakK.RaisingBridgeCutPull

/-!
# Arbitrary sliding observations of a clipped mesh

Starting the observation at an arbitrary lattice site only changes
the initial offset and the labels of the neighbouring tiles. On a
bounded displacement range their number is independent of both sides.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open OrdinaryLaw

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {k h N : ℕ} {L Y M : ℝ}

set_option maxHeartbeats 800000 in
theorem sliding_read_cost (hs : AffineStable S) (hN : 0 < N) (hM : 0 ≤ M)
    (z p : 𝓞 K) (hd : ∀ v : ↥(cube e h), p*v.val ∈ centredBox e (M*N))
    {X : 𝓞 K → ℂ} (hread : ∀ y : 𝓞 K, SignedAtom (cutWords e S k N)
      (fun v : ↥(cube e N) => X ((N : 𝓞 K)*y+v.val))) :
    WaveCost (cutWords e S (k+2*dK) h) ((tiles e (M+1)).card : ℝ)
      (fun v => X (z+p*v.val)) := by
  let f (y : 𝓞 K) (v : ↥(cube e N)) := -X ((N : 𝓞 K)*y+v.val)
  let u (v : ↥(cube e h)) := p*v.val
  let a : ↥(cube e N) := ⟨position e N z,tile_position e hN z⟩
  let msg : TileMessage e N M (𝓞 K) := (a,fun j => some (address e N z+j.val))
  have hf (y : 𝓞 K) : WaveCost (cutWords e S k N) 1 (f y) := (hread y).neg.cost
  have hc := tileDecode_cost e hN u f zero_le_one zero_le_one hf msg
    (pullPieces_cut e hN hs p M a)
  have he : (fun v => tileDecode e hN f msg (u v)) = fun v => X (z+u v) := by
    funext v
    let x := a.val + u v
    have hj : address e N x ∈ tiles e (M+1) := offset_address e hN hM a (hd v)
    have hz : N • (address e N z+address e N x) + position e N x = z + u v := by
      rw [smul_add,add_assoc,add_comm (N • address e N x),tile_reassemble]
      change N • address e N z + (position e N z + u v) = _
      rw [← add_assoc,add_comm (N • address e N z),tile_reassemble]
    unfold tileDecode
    dsimp only [msg]
    rw [dite_eq_left hj]
    simp only [optionWord,f,neg_neg,← nsmul_eq_mul]
    exact congrArg X hz
  rw [he,mul_one,mul_one] at hc
  exact hc

theorem sliding_cut_cost (hs : AffineStable S) (hN : 0 < N) (hM : 0 ≤ M)
    (z p : 𝓞 K) (hd : ∀ v : ↥(cube e h), p*v.val ∈ centredBox e (M*N))
    {X : 𝓞 K → ℂ} (hX : X ∈ cutMesh e S k L Y N) :
    WaveCost (cutWords e S (k+2*dK) h) ((tiles e (M+1)).card : ℝ)
      (fun v => X (z+p*v.val)) :=
  sliding_read_cost hs hN hM z p hd hX.2

end SarnakK.PrimeTransfer
