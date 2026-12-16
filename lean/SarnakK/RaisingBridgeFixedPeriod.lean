module

public import SarnakK.RaisingBridgeMovingSum
public import SarnakK.RaisingBridgeLabelBound

/-!
# Arbitrary periodic multipliers at a fixed modulus
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke ColourMatrix Frequency ResidueProjection

variable {ι : Type} [Fintype ι] {I : ι → Set (𝓞 K)}
    {L X H C ρ ε : ℝ} {D d : ℕ} {g ψ : ι → 𝓞 K → ℂ} {f : 𝓞 K → ℂ}

def MovingEstimate (f : 𝓞 K → ℂ) (L X H C : ℝ) (D : ℕ) (ρ ε : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ D →
    ∀ η : MulChar (labelRing K d) ℂ, ∀ F : 𝓞 K → ℂ, EigenResidue η F →
    ∀ Z : 𝓞 K → ℂ, MovingTest Z L X H C D ρ →
      ‖∑ n ∈ annulus K (2*L) X, f n * F n * Z n‖ ≤ ε

/-- A bounded multiplier constant on classes of a window-specific modulus. -/
def WindowPeriod (ψ : ι → 𝓞 K → ℂ) (D : ℕ) : Prop :=
  ∀ i, (∀ n, ‖ψ i n‖ ≤ 1) ∧ ∃ d : ℕ, 0 < d ∧ d ≤ D ∧
    ∀ x y, reduceLabel K d x = reduceLabel K d y → ψ i x = ψ i y

theorem LocalWindows.fixed_period (w : LocalWindows I L X H C)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hg : WindowFactor I g H D ρ)
    (hd : 0 < d) (hd' : d ≤ D)
    (ha : ∀ i n, ‖ψ i n‖ ≤ 1)
    (hp : ∀ i x y, reduceLabel K d x = reduceLabel K d y → ψ i x = ψ i y)
    (he : MovingEstimate f L X H C D ρ ε) :
    ‖∑ n ∈ annulus K (2*L) X, f n * windowSum I g (fun i => ψ i n) n‖ ≤
      (d:ℝ)^dK*ε := by
  let : Finite (labelRing K d) := (Ideal.absNorm_ne_zero_iff _).mp
    (by rw [Ideal.absNorm_span_natCast]; exact pow_ne_zero _ hd.ne')
  let : Fintype (labelRing K d) := Fintype.ofFinite _
  have hcard : Fintype.card (labelRing K d) = d^dK := by
    refine (ideal_quotient_card (Ideal.span {(d:𝓞 K)})).trans ?_
    rw [Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank]
  choose r hr using (show Function.Surjective (reduceLabel K d) from Ideal.Quotient.mk_surjective)
  let T := annulus K (2*L) X
  let Z (a : labelRing K d) := windowSum I g (fun i => ψ i (r a))
  let b (a : labelRing K d) (n : 𝓞 K) := if reduceLabel K d n = a then (1:ℂ) else 0
  have hb (a) : ‖∑ n ∈ T, f n * b a n * Z a n‖ ≤ ε := by
    apply one_residue_bound hd a
    exact fun η F hF => he d hd hd' η F hF _ (w.glued (Nat.cast_nonneg D) hρ hρ' hg fun i => ha i _)
  have ht (n : 𝓞 K) : windowSum I g (fun i => ψ i n) n = Z (reduceLabel K d n) n := by
    exact Finset.sum_congr rfl fun i _ => congrArg (· * g i n) (hp i n _ (hr _).symm)
  have hh : (∑ n ∈ T, f n * windowSum I g (fun i => ψ i n) n) =
      ∑ a, ∑ n ∈ T, f n * b a n * Z a n := by
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [b,ht n]
  rw [hh]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun a _ => hb a)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,Nat.cast_pow]

end SarnakK.PrimeTransfer
