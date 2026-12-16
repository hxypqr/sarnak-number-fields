module

public import SarnakK.SignBridgeGraphParams
public import SarnakK.SignBridgeGraphEnvelope
public import SarnakK.RaisingBridgeDeletion

/-!
# Deleting ordered marks uniformly in the enlarged window and word family
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Ordered

set_option maxHeartbeats 1100000 in
theorem height_deletion (A : BallSupply K) (e : Coordinates K) {a b J : ℕ}
    (ha : 0 < a) (hb : 1 < b) (hJ : 0 < J) {L : ℝ} (hL : 1 < L) (B m : ℕ) :
    ∃ n : ℕ, ∀ᶠ X : ℝ in atTop, ∀ {i u H : ℕ},
      MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ D : ℕ, i+1 ≤ D → D^n ≤ 2^i →
      ∀ {N k : ℕ} {β R W M : ℝ} {S : Set (𝓞 K → ℂ)},
      Ready e A P J i u H N L X β R W M ((D:ℝ)^2)⁻¹ ((D:ℝ)^5)⁻¹ →
      AffineStable S → (∀ f ∈ S, ∀ x, ‖f x‖ ≤ 1) →
      HasSignedCover (cutWords e S k (2^i)) (2^i) (D^m) ((D:ℝ)^6)⁻¹ →
      MarkDeletion e S k (enlargement β*H) N (2*L) X ((D:ℝ)^5)⁻¹ P (A.T (2^u)) J (2^u) := by
  have h₁ : 1 < 2*L := by linarith
  obtain ⟨C,hC,hgrid⟩ := primary_grid e h₁ B J
  obtain ⟨n,h⟩ := height_envelope e A a J m hJ (by positivity : 0 < (2*C)^dK)
  have hi := (primary_bounds A).and ((primary_square A J).and A.dyadic_away)
  have ht := eventually_indices ha hb B J hi (eventually_ge_atTop (0:ℕ)) h
  refine ⟨n,?_⟩
  filter_upwards [ht,hgrid,primary_room (K := K) B J] with X ht' ⟨hx,hg⟩ hroom
  intro i u H hw hr P hp hm D hD hn N k β R W M S ready hs hu hnet
  obtain ⟨⟨hsize,hsq,hd⟩,_,henv⟩ := ht' hw D hD
  obtain ⟨hm₁,hn'⟩ := hsize P hp
  let _ := gridClasses (primary_prime hp) J
  have hq : 0 < (2:ℕ)^u := by positivity
  have hH := Nat.le_mul_of_pos_left H (enlargement_pos β)
  have he := henv hD hn hx hw P hp hm hm₁ hn' hu hnet
  exact ready.geom.mark_deletion hs (zero_lt_one.trans h₁) hq
    ((hq.trans_le hw.long).trans_le hH) ((hw.tile_side hb hx).trans hH) ready.plus
    (hg hw).2 (mul_div_cancel₀ _ (by positivity)) (primary_prime hp) (primary_coprime hp)
    (fun p => hd i p.val (hp p.property)) (hroom hw hr _ (hsq P hp)) he

end SarnakK.PrimeTransfer.MarkGraph
