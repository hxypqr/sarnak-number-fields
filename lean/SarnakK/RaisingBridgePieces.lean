module

public import SarnakK.RaisingBridgeTiles
public import SarnakK.RaisingBridgeSlices

/-!
# Cost of each decoded row

Separate the row into the sites reading each lower address. A single
atom pulled back along one of those pieces is the only dictionary
closure needed. The number of pieces is independent of the side length.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K] (e : Coordinates K)
    {h : ℕ} (hh : 0 < h) {T : Type}

variable {M : ℝ} {I : Type}

def tilePiece (u : I → 𝓞 K) (a : ↥(cube e h)) (j : ↥(tiles e (M+1))) :
    (↥(cube e h) → ℂ) →ₗ[ℝ] (I → ℂ) where
  toFun := fun b i =>
    let x := a.val + u i
    if address e h x = j.val then -b ⟨position e h x,tile_position e hh x⟩ else 0
  map_add' := by
    intro f g
    funext i
    dsimp only [Pi.add_apply]
    split <;> simp [add_comm]
  map_smul' := by
    intro r f
    funext i
    dsimp only [Pi.smul_apply,RingHom.id_apply]
    split <;> simp

theorem tileDecode_sum (u : I → 𝓞 K) (f : T → ↥(cube e h) → ℂ)
    (a : TileMessage e h M T) :
    (fun i => tileDecode e hh f a (u i)) =
      ∑ j, tilePiece e hh u a.1 j (optionWord f (a.2 j)) := by
  funext i
  rw [Finset.sum_apply]
  unfold tileDecode
  dsimp only
  split
  · rename_i hj
    let j : ↥(tiles e (M+1)) := ⟨_,hj⟩
    rw [Finset.sum_eq_single j]
    · simp [tilePiece,j]
    · intro k _ hk
      have he : address e h (a.1.val + u i) ≠ k.val := fun h => hk (Subtype.ext h.symm)
      simp [tilePiece,he]
    · simp
  rename_i hj
  symm
  refine Finset.sum_eq_zero fun k _ => ?_
  have he : address e h (a.1.val + u i) ≠ k.val := fun h => hj (h.symm ▸ k.property)
  simp [tilePiece,he]

theorem tileDecode_cost (u : I → 𝓞 K) (f : T → ↥(cube e h) → ℂ)
    {U : Set (↥(cube e h) → ℂ)} {B : Set (I → ℂ)} {c H : ℝ}
    (hc : 0 ≤ c) (hH : 0 ≤ H) (hf : ∀ k, WaveCost U H (f k))
    (a : TileMessage e h M T)
    (hp : ∀ j : ↥(tiles e (M+1)), ∀ b ∈ U, WaveCost B c (tilePiece e hh u a.1 j b)) :
    WaveCost B (((tiles e (M+1)).card : ℝ) * (c * H))
      (fun i => tileDecode e hh f a (u i)) := by
  have h (k : Option T) : WaveCost U H (optionWord f k) := by
    cases k with
    | none => exact .increase hH .zero
    | some k => exact hf k
  have hw := WaveCost.weighted Finset.univ (fun _ : ↥(tiles e (M+1)) => (1:ℝ))
    (fun j => tilePiece e hh u a.1 j (optionWord f (a.2 j)))
    (fun _ _ => zero_le_one) (fun j _ => (h _).map _ hc (hp j))
  rw [tileDecode_sum]
  simpa only [one_smul,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
    nsmul_eq_mul,mul_one] using hw

end SarnakK.PrimeTransfer
