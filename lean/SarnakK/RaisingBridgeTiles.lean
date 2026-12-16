module

public import SarnakK.RaisingBridgeAddresses

/-!
# One offset and a bounded table of lower words

The address of a translated coordinate is computed relative to the
lower block containing the row origin. Only a fixed set of neighboring
addresses is queried when the displacements are bounded in box units.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K] (e : Coordinates K)
    {h : ℕ} (hh : 0 < h) {T : Type}

abbrev TileMessage (h : ℕ) (M : ℝ) (T : Type) :=
  ↥(cube e h) × (↥(tiles e (M+1)) → Option T)

def tileMessage {J : Finset (𝓞 K)} (M : ℝ) (b : ↥J → T) (c : 𝓞 K) :
    TileMessage e h M T :=
  (⟨position e h c,tile_position e hh c⟩, fun j => addressCode b (address e h c + j.val))

variable {M : ℝ}

def tileDecode (f : T → ↥(cube e h) → ℂ) (a : TileMessage e h M T) (t : 𝓞 K) : ℂ :=
  let x := a.1.val + t
  if hj : address e h x ∈ tiles e (M+1) then
    -optionWord f (a.2 ⟨address e h x,hj⟩) ⟨position e h x,tile_position e hh x⟩
  else 0

theorem tileDecode_bound (f : T → ↥(cube e h) → ℂ) {H : ℝ} (hH : 0 ≤ H)
    (hf : ∀ j u, ‖f j u‖ ≤ H) (a : TileMessage e h M T) (t : 𝓞 K) :
    ‖tileDecode e hh f a t‖ ≤ H := by
  unfold tileDecode
  dsimp only
  split
  · rename_i hj
    rw [norm_neg]
    cases a.2 ⟨_,hj⟩ with
    | none => simpa [optionWord] using hH
    | some j => exact hf j _
  simpa using hH

include hh in
theorem tileMessage_log [Fintype T] :
    Real.log (Fintype.card (TileMessage e h M T)) =
      Real.log ((cube e h).card) +
        ((tiles e (M+1)).card : ℝ) * Real.log ((Fintype.card T : ℝ) + 1) := by
  have hc : 0 < ((cube e h).card : ℝ) := by rw [card_cube]; positivity
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_option,Fintype.card_coe,
    Fintype.card_coe,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    Real.log_mul hc.ne' (by positivity),Real.log_pow]

variable {J : Finset (𝓞 K)} {p : ↥J → ℝ} {s δ : ℝ}
    (G : HarmonicGrid K ↥(cube e h) p s δ) (z : 𝓞 K)
    (hs : ∀ y u, G.site y u = z + h • y.val + u.val)

include hs in
theorem HarmonicGrid.decode_at (b : ↥J → T) (f : T → ↥(cube e h) → ℂ)
    (c t : 𝓞 K) (hM : 0 ≤ M) (ht : t ∈ centredBox e (M*h)) :
    tileDecode e hh f (tileMessage e hh M b c) t =
      -G.write (fun y => f (b y)) (z+c+t) := by
  let a : ↥(cube e h) := ⟨position e h c,tile_position e hh c⟩
  let x := a.val + t
  have hj : address e h x ∈ tiles e (M+1) := offset_address e hh hM a ht
  have he : z + c + t = z + h • (address e h c + address e h x) + position e h x := by
    rw [smul_add]
    have hx := tile_reassemble e h x
    have hc := tile_reassemble e h c
    change position e h x + h • address e h x = position e h c + t at hx
    abel_nf at hx hc ⊢
    grind
  rw [he]
  let u : ↥(cube e h) := ⟨position e h x,tile_position e hh x⟩
  change _ = -G.write _ (z + h • (address e h c + address e h x) + u.val)
  rw [G.at_address e hh z hs]
  unfold tileDecode tileMessage
  dsimp only
  rw [dite_eq_left hj]

end SarnakK.PrimeTransfer
