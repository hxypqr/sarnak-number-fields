module

public import SarnakK.RowsKPrune

/-!
# The cost of restoring minimum degree on a dense set of edges
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
open Overlap OrdinaryLaw MarkGraph Filter Flatten
variable {Z P S : Finset (𝓞 K)} {E G H : Arcs Z P}

theorem network_density {t θ L X R C : ℝ} {h Q N D k : ℕ} {F : ↥Z → 𝓞 K → ℂ}
    (rich : Rich Z P E F h Q N L X R C θ) (hh : 0 < h) (hx : 0 < X)
    (hD : 0 < D) (hc : C < D) (hp : 0 < P.card)
    (hn : Network G S t) (hend : Ends G (fun z => z.val ∈ S)) (hsub : H ⊆ G)
    {V : 𝓞 K → Prop} (hv : Ends H (fun z => V z.val))
    (hd : ((D:ℝ)^k)⁻¹*(X/(h:ℝ))^dK*(P.card:ℝ)^2 ≤ (H.card:ℝ)) :
    ∃ G' ⊆ G, ∃ S' ⊆ S, Network G' S' ((D:ℝ)^(k+1))⁻¹ ∧
      Ends G' (fun z => z.val ∈ S') ∧ ∀ x ∈ S', V x := by
  apply Network_refine hn hend hsub hv (by positivity) hp
  refine lt_of_lt_of_le ?_ hd
  have hz : (Z.card:ℝ) < (D:ℝ)*(X/h)^dK := by
    rw [div_pow,← mul_div_assoc,lt_div_iff₀ (by positivity)]
    exact rich.pack.trans_lt (mul_lt_mul_of_pos_right hc (by positivity))
  have hl := mul_lt_mul_of_pos_left hz
    (show 0 < ((D:ℝ)^(k+1))⁻¹*(P.card:ℝ)^2 by positivity)
  refine hl.trans_eq ?_
  rw [pow_succ]
  field_simp

theorem network_exponent {D p k : ℕ} (hD : 0 < D) (hk : k+1 ≤ p) :
    1 ≤ ((D:ℝ)^(k+1))⁻¹ * (D:ℝ)^p := by
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  rw [← div_eq_inv_mul,one_le_div (by positivity)]
  exact pow_le_pow_right₀ hd hk

end SarnakK.PrimeTransfer.ArchPeriod
