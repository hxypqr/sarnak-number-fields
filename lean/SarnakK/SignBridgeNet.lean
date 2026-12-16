module

public import SarnakK.IdealErase
public import SarnakK.SignBridgePeriod

/-!
# Uniform deletion for a net depending on public residues

The finite list can change with the public residue. The actual word
need only be close on the cube and its choice may depend on all the
residues, or on additional arithmetic information at the centre.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology
open scoped Classical BigOperators

variable {I J U : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
variable {Z : I → Type} [∀ i, Fintype (Z i)]
variable (row : ∀ i, (U → ℂ) → Z i → ℂ) (D : J → I → U → ℂ)

def netEnvelope (B η : ℝ) (z : ∀ i, Z i) : ℝ :=
  (⨆ j, ‖𝔼 i, row i (D j i) (z i)‖) + B * η

omit [Nonempty J] [∀ i, Fintype (Z i)] in
theorem net_dominates {B η : ℝ}
    (hsub : ∀ i a b z, row i (a-b) z = row i a z - row i b z)
    (hb : ∀ i a, (∀ x, ‖a x‖ ≤ η) → ∀ z, ‖row i a z‖ ≤ B * η)
    (F : I → U → ℂ) (hF : ∃ j, ∀ i x, ‖F i x - D j i x‖ ≤ η) (z : ∀ i, Z i) :
    ‖𝔼 i, row i (F i) (z i)‖ ≤ netEnvelope row D B η z := by
  obtain ⟨j,hj⟩ := hF
  have herr : ‖(𝔼 i, row i (F i) (z i)) - (𝔼 i, row i (D j i) (z i))‖ ≤ B * η := by
    rw [← Finset.expect_sub_distrib,Fintype.expect_eq_sum_div_card,norm_div,
      Complex.norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : I, B * η := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← hsub]
        exact hb i _ (hj i) (z i)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
  have hdom : ‖𝔼 i, row i (D j i) (z i)‖ ≤ ⨆ k, ‖𝔼 i, row i (D k i) (z i)‖ :=
    le_ciSup (f := fun k => ‖𝔼 i, row i (D k i) (z i)‖) (Set.finite_range _).bddAbove j
  exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans herr)).trans
    (add_le_add hdom le_rfl)

omit [Nonempty I] in
theorem net_average [∀ i, Nonempty (Z i)] {B C ε : ℝ}
    (hc : ∀ i a, ∑ z, row i a z = 0)
    (hb : ∀ i a, (∀ x, ‖a x‖ ≤ C) → ∀ z, ‖row i a z‖ ≤ B * C)
    (hd : ∀ j i x, ‖D j i x‖ ≤ C)
    (hB : 0 < B) (hC : 0 < C) (he : 0 < ε) (he' : ε ≤ 1)
    (hsize : (Fintype.card J : ℝ) ≤ Real.exp (ε^2/8 * Fintype.card I))
    (hlarge : 2 ≤ ε * (ε^2/8 * Fintype.card I)) (η : ℝ) :
    (𝔼 z, netEnvelope row D B η z) ≤ 4*(B*C)*ε + B*η := by
  have h := erase_complex_max (Z := Z) (fun j i => row i (D j i))
    (fun _ i => hc i _) (mul_pos hB hC) (fun j i => hb i _ (hd j i))
    he he' hsize hlarge
  unfold netEnvelope
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact add_le_add h.2 le_rfl

theorem net_arithmetic {R : Type} [CommRing R]
    {A : ℝ → Finset R} {W : ℝ → ℝ} (reg : RegularWindows A W)
    (q : Ideal R) [Fintype (R ⧸ q)] (p : I → Ideal R) [∀ i, Fintype (R ⧸ p i)]
    (hq : ∀ i, IsCoprime q (p i)) (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (ρ : R ⧸ q → ℝ) (hρ : ∀ b, 0 ≤ ρ b) (hmean : (𝔼 b, ρ b) = 1)
    (r : R ⧸ q → ∀ i, (U → ℂ) → R ⧸ p i → ℂ)
    (d : R ⧸ q → J → I → U → ℂ) {B C η ε δ : ℝ}
    (hsub : ∀ t i a b z, r t i (a-b) z = r t i a z - r t i b z)
    (hc : ∀ t i a, ∑ z, r t i a z = 0)
    (hb : ∀ t, ∀ L : ℝ, 0 ≤ L → ∀ i a, (∀ x, ‖a x‖ ≤ L) → ∀ z, ‖r t i a z‖ ≤ B * L)
    (hd : ∀ b j i x, ‖d b j i x‖ ≤ C)
    (hB : 0 < B) (hC : 0 < C) (hη : 0 ≤ η) (he : 0 < ε) (he' : ε ≤ 1) (hδ : 0 < δ)
    (hsize : (Fintype.card J : ℝ) ≤ Real.exp (ε^2/8 * Fintype.card I))
    (hlarge : 2 ≤ ε * (ε^2/8 * Fintype.card I)) :
    ∀ᶠ T in atTop, ∀ F : R → I → U → ℂ,
      (∀ n ∈ A T, 0 < ρ (Ideal.Quotient.mk q n) → ∃ j, ∀ i x, ‖F n i x - d (Ideal.Quotient.mk q n) j i x‖ ≤ η) →
      (∑ n ∈ A T, ρ (Ideal.Quotient.mk q n) * ‖𝔼 i, r (Ideal.Quotient.mk q n) i (F n i) (Ideal.Quotient.mk (p i) n)‖) ≤
        (A T).card * (4*(B*C)*ε + B*η) + δ * W T := by
  let E := fun b z => ρ b * netEnvelope (r b) (d b) B η z
  have hm : (𝔼 b, 𝔼 z, E b z) ≤ 4*(B*C)*ε + B*η := by
    calc
      _ ≤ 𝔼 b, ρ b * (4*(B*C)*ε + B*η) := by
        refine Finset.expect_le_expect fun b _ => ?_
        unfold E
        rw [← Finset.mul_expect]
        exact mul_le_mul_of_nonneg_left
          (net_average (r b) (d b) (hc b) (hb b C hC.le) (hd b) hB hC he he' hsize hlarge η) (hρ b)
      _ = _ := by rw [← Finset.expect_mul,hmean,one_mul]
  filter_upwards [periodic_envelope reg q p hq hp E hm hδ] with T hT F hf
  refine hT _ fun n hn => ?_
  unfold E
  rcases (hρ (Ideal.Quotient.mk q n)).eq_or_lt with hz|hz
  · rw [← hz,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left
      (net_dominates (r (Ideal.Quotient.mk q n)) (d (Ideal.Quotient.mk q n))
        (hsub _) (hb _ η hη) (F n) (hf n hn hz) _) hz.le

end SarnakK.OrdinaryLaw
