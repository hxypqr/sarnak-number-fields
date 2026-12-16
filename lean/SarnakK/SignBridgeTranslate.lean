module

public import SarnakK.SignBridgeDensity
public import SarnakK.Transversal

/-!
# Alignment does not bias a periodic weight on the translated sites

The uniform cube supplies exactly one representative of each residue
class modulo the side. The statement applies even if the period of the
weight is not coprime to the alignment modulus.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField
open scoped Classical BigOperators NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
variable {H : ℕ} {q : Ideal (𝓞 K)} {T : Finset (𝓞 K)}

theorem aligned_mean_shift (e : Coordinates K) (hH : 0 < H)
    (ha : q ≤ Ideal.span ({(H : 𝓞 K)} : Set (𝓞 K))) (z : ModRing K H)
    [Fintype (𝓞 K ⧸ q)] (F : 𝓞 K ⧸ q → ℝ) :
    (𝔼 b, 𝔼 x : ↥(cube e H), alignmentDensity ha z b *
      F (b + Ideal.Quotient.mk q x.val)) = 𝔼 b, F b := by
  have h (x : ↥(cube e H)) :
      (𝔼 b, alignmentDensity ha z b * F (b + Ideal.Quotient.mk q x.val)) =
      𝔼 b, alignmentDensity ha z (b - Ideal.Quotient.mk q x.val) * F b := by
    refine Fintype.expect_equiv (Equiv.addRight (Ideal.Quotient.mk q x.val)) _ _ ?_
    intro b
    simp only [Equiv.coe_addRight,add_sub_cancel_right]
  have h₀ (b : 𝓞 K ⧸ q) :
      (𝔼 x : ↥(cube e H), alignmentDensity ha z (b - Ideal.Quotient.mk q x.val)) = 1 := by
    let y := (cube_transversal e hH).symm (Ideal.Quotient.factor ha b - z)
    have hy (x : ↥(cube e H)) : Ideal.Quotient.factor ha (b - Ideal.Quotient.mk q x.val) = z ↔
        x = y := by
      have hsub (a b c : ModRing K H) : a - b = c ↔ b = a - c := by
        rw [sub_eq_iff_eq_add,eq_sub_iff_add_eq,add_comm b,eq_comm]
      rw [map_sub,Ideal.Quotient.factor_mk,hsub]
      exact (Equiv.eq_symm_apply (cube_transversal e hH)).symm
    simp only [alignmentDensity,hy,Fintype.expect_eq_sum_div_card,Fintype.sum_ite_eq',
      Fintype.card_coe,card_cube,Nat.cast_pow]
    exact div_self (by positivity)
  rw [Finset.expect_comm]
  simp only [h]
  rw [Finset.expect_comm]
  simp only [← Finset.expect_mul,h₀,one_mul]

def publicMark (ht : ∀ p ∈ T, q ≤ Ideal.span {p}) (b : 𝓞 K ⧸ q) : ℝ :=
  𝔼 p : ↥T, idealMark (ht p.val p.property) b

theorem publicMark_mk (ht : ∀ p ∈ T, q ≤ Ideal.span {p}) (n : 𝓞 K) :
    publicMark ht (Ideal.Quotient.mk q n) = markAt T n := by
  simp only [publicMark,idealMark_mk,Ideal.mem_span_singleton,markAt,mul_ite,mul_one,mul_zero]

theorem publicMark_nonneg (ht : ∀ p ∈ T, q ≤ Ideal.span {p}) (b : 𝓞 K ⧸ q) :
    0 ≤ publicMark ht b := by
  obtain ⟨n,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [publicMark_mk]
  exact markAt_nonneg _ _

theorem publicMark_mean [Fintype (𝓞 K ⧸ q)] [Nonempty ↥T]
    (ht : ∀ p ∈ T, q ≤ Ideal.span {p}) : (𝔼 b, publicMark ht b) = 1 := by
  unfold publicMark
  rw [Finset.expect_comm]
  simp only [idealMark_mean,Fintype.expect_const]

end SarnakK.OrdinaryLaw
