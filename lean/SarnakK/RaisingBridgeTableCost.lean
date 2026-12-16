module

public import SarnakK.RaisingBridgeDecoder
public import SarnakK.RaisingBridgeApproximation

/-!
# A single table alphabet works for costs and entropy

Restrict the table decoder to a fixed upper residue. A lower word
contributes only on the part using its address. The cost bound is
the number of addresses times the single-piece cost, while the
entropy charges the offset and one finite code per address.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K] (e : Coordinates K)
    {h : ℕ} (hh : 0 < h) {T X V : Type}
    {P : Finset (𝓞 K)} {M H : ℝ}

def sliceShift (P : Finset (𝓞 K)) (z : V → 𝓞 K) (d : ↥P) (r : PrimeAlphabet P d)
    (v : Slice (primeClasses P z) d r) : 𝓞 K :=
  rowDisplacement z d.val r v.val

theorem table_slice_cost (z : V → 𝓞 K)
    (f : T → ↥(cube e h) → ℂ) (hH : 0 ≤ H) (hf : ∀ j u, ‖f j u‖ ≤ H)
    {U : Set (↥(cube e h) → ℂ)} (B : ∀ d r, Set (Slice (primeClasses P z) d r → ℂ))
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hw : ∀ k, WaveCost U a (f k))
    (hp : ∀ d r v (j : ↥(tiles e (M+1))), ∀ b ∈ U,
      WaveCost (B d r) c (tilePiece e hh (sliceShift P z d r) v j b))
    (hs : ((tiles e (M+1)).card : ℝ) * (c * a) ≤ H)
    (d : ↥P) (r : PrimeAlphabet P d) (j : TileMessage e h M T) :
    WaveCost (B d r) H (sliceWord (primeClasses P z) d r
      ((tableWords e hh P M z f hH hf).decode d (r,j))) := by
  exact WaveCost.increase hs (tileDecode_cost e hh (sliceShift P z d r) f hc ha hw j (hp d r j.1))

def tableCost (h : ℕ) (M : ℝ) (T : Type) [Fintype T] (d : ↥P) :=
  Real.log (OrdinaryLaw.mass d.val) + (Real.log ((cube e h).card) +
    ((tiles e (M+1)).card : ℝ) * Real.log ((Fintype.card T : ℝ) + 1))

include hh in
theorem table_entropy [Fintype T] [∀ d, Fintype (PrimeAlphabet P d)] (d : ↥P) :
    Real.log (Fintype.card (PrimeAlphabet P d × TableAlphabet e P h M T d)) =
      tableCost e h M T d := by
  let _ : Nonempty (PrimeAlphabet P d) := ⟨latticeClass d.val 0⟩
  let _ : Nonempty (TableAlphabet e P h M T d) :=
    ⟨⟨⟨position e h 0,tile_position e hh 0⟩,fun _ => none⟩⟩
  have he : (Fintype.card (PrimeAlphabet P d) : ℝ) = OrdinaryLaw.mass d.val :=
    congrArg (Nat.cast : ℕ → ℝ) (ideal_quotient_card (Ideal.span {d.val}))
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),he]
  exact congrArg (Real.log (OrdinaryLaw.mass d.val) + ·) (tileMessage_log e hh)

theorem WaveCost.unit_bound {V : Type} {U : Set (V → ℂ)} {a : V → ℂ}
    (ha : WaveCost U H a) (hu : ∀ b ∈ U, ∀ v, ‖b v‖ ≤ 1) (v : V) : ‖a v‖ ≤ H := by
  obtain ⟨M,hc,hv⟩ := ha.mixture
  rw [← hc,← hv,WaveMixture.value,WaveMixture.cost,Finset.sum_apply]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
  rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (M.nonneg i)]
  exact mul_le_of_le_one_right (M.nonneg i) ((M.signed i).unit_bound hu v)

end SarnakK.PrimeTransfer
