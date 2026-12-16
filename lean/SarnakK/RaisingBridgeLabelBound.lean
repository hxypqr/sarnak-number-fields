module

public import SarnakK.RaisingBridgeLabelOrbit

/-!
# A fixed residue costs one eigenfunction estimate

Orthogonality on its orbit gives a convex average. This includes
residues which are zero divisors and the zero class.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke ColourMatrix Frequency ResidueProjection

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem one_residue_bound {d : ℕ} (hd : 0 < d) (a : labelRing K d)
    {T : Finset (𝓞 K)} {f g : 𝓞 K → ℂ} {ε : ℝ}
    (h : ∀ η : MulChar (labelRing K d) ℂ, ∀ F : 𝓞 K → ℂ, EigenResidue η F →
      ‖∑ n ∈ T, f n * F n * g n‖ ≤ ε) :
    ‖∑ n ∈ T, f n * (if reduceLabel K d n = a then (1:ℂ) else 0) * g n‖ ≤ ε := by
  let H := MulAction.stabilizer (labelRing K d)ˣ a
  let : Finite (labelRing K d)ˣ := residue_units_finite K hd
  let : Fintype ((labelRing K d)ˣ ⧸ H) := Fintype.ofFinite _
  let : Fintype (orbitCharacter a) := orbitType a
  let W (ψ : orbitCharacter a) (n : 𝓞 K) := factor a ψ (reduceLabel K d n)
  let M := Fintype.card (orbitCharacter a)
  have hp : 0 < (M:ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hb (ψ : orbitCharacter a) : ‖∑ n ∈ T, f n * W ψ n * g n‖ ≤ ε :=
    h (quotientCharacter H ψ) (W ψ)
      (EigenResidue.of_label (factor a ψ) (factor_norm ψ) (factor_mul a ψ))
  apply le_of_mul_le_mul_left _ hp
  have he : (M:ℂ) * (∑ n ∈ T, f n * (if reduceLabel K d n = a then (1:ℂ) else 0) * g n) =
      ∑ ψ, ∑ n ∈ T, f n * W ψ n * g n := by
    rw [Finset.sum_comm (s := Finset.univ),Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_mul,← Finset.mul_sum]
    unfold W
    rw [factor_sum]
    unfold M
    ring
  rw [← Complex.norm_natCast M,← norm_mul,he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun ψ _ => hb ψ)).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Complex.norm_natCast]

end SarnakK.PrimeTransfer
