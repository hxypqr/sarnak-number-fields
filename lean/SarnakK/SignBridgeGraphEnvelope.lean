module

public import SarnakK.SignBridgeGraphVariance
public import SarnakK.RaisingBridgeTileRate

/-!
# A primary period envelope with growing orbit height, degree and cut complexity
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Ordered

theorem accuracy (J m : ℕ) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ D : ℕ in atTop, 2 ≤ D ∧
      ((D:ℝ)^6)⁻¹ ≤ (((D:ℝ)^5)⁻¹/R)/16 ∧
      16*(J+2:ℝ)*(((D:ℝ)^5)⁻¹/R)⁻¹ ≤ (D:ℝ)^(m+7) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop 2,ht.eventually (eventually_ge_atTop (16*R)),
    ht.eventually (eventually_ge_atTop (16*(J+2:ℝ)*R))] with D hD h₁ h₂
  have hd : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hp : 0 < (D:ℝ) := zero_lt_one.trans_le hd
  refine ⟨hD,?_,?_⟩
  · field_simp
    linarith only [h₁]
  rw [inv_div,div_inv_eq_mul]
  refine le_trans ?_ (pow_le_pow_right₀ hd (by omega : 6 ≤ m+7))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right h₂
    (by positivity : 0 ≤ (D:ℝ)^5)).trans_eq ?_) <;> ring

set_option maxHeartbeats 1200000 in
theorem height_envelope (e : Coordinates K) (A : BallSupply K) (a J m : ℕ)
    (hJ : 0 < J) {R : ℝ} (hR : 0 < R) :
    ∃ n : ℕ, ∀ᶠ D : ℕ in atTop, ∀ {b B i u H : ℕ} {X : ℝ}, i+1 ≤ D → D^n ≤ 2^i →
      1 < Real.log X → MarkedWindow a b B J i u H X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      realMass P ≤ 1 → (P.card:ℝ) ≤ 2*((2^i : ℕ):ℝ)^dK →
      ∀ [_inst : ∀ p : ↥P, Fintype (𝓞 K ⧸ (principalRow P p)^J)],
      ∀ {S : Set (𝓞 K → ℂ)} {k : ℕ}, (∀ f ∈ S, ∀ x, ‖f x‖ ≤ 1) →
      HasSignedCover (cutWords e S k (2^i)) (2^i) (D^m) ((D:ℝ)^6)⁻¹ →
        PeriodEnvelope e S k (2^i) P J (((D:ℝ)^5)⁻¹/R) := by
  obtain ⟨C,hC,hrow⟩ := row_bound e
  obtain ⟨n,hv⟩ := height_variance K a J m C
  refine ⟨n,?_⟩
  filter_upwards [hv,accuracy J m hR] with D h ⟨hd,h₁,h₂⟩
  intro b B i u H X hi hn hx hw P hp hm hm₁ hs inst S k hu hnet
  have hd' : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hp' := zero_lt_one.trans_le hd'
  obtain ⟨U,hU,hcard,⟨net⟩⟩ := hnet.weaken h₁
  let _ := hU
  obtain ⟨hne,hpm⟩ := hw.primary_mass hx hp hm
  let t := (D:ℝ)^(m+7)
  have hti : (i:ℝ)+1 ≤ t :=
    (show (i:ℝ)+1 ≤ (D:ℝ) by exact_mod_cast hi).trans (le_self_pow₀ hd' (by omega))
  have ht : 1 ≤ t := one_le_pow₀ hd'
  have ht' := zero_lt_one.trans_le ht
  have he := tile_loss ht (h i hn).1 hs (height_entropy hd hi hcard) (h i hn).2
    hm₁ (by positivity) h₂
  have hh : 0 < (2:ℕ)^i := by positivity
  refine period_envelope (primary_prime hp) hne (primary_coprime hp) hJ hu hC.le
    hh (hrow _ hh A P hp) ht' (W := tileHeight a J t) ?_
    (by positivity : 0 < t^3) he.1 net (by positivity) he.2
  rw [div_eq_mul_inv]
  exact pow_le_pow_left₀ (mul_nonneg ht'.le (inv_nonneg.mpr
    (realMass_pos hne (primary_prime hp)).le)) (mul_le_mul_of_nonneg_left (hpm.trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hti (Nat.cast_nonneg _)) 5))
    ht'.le) J

end SarnakK.PrimeTransfer.MarkGraph
