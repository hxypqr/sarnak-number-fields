module

public import SarnakK.SignBridgeNet
public import SarnakK.SignBridgeArithmetic

/-!
# Variable bounds when removing the large prime marks

The constant in the packing estimate is chosen before the ratio
of the prime norm to the cube volume. In particular that ratio can
grow along the sequence. The test can be multiplied by a function
of the public residue before the net argument.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField
open scoped Classical BigOperators NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem markedCubeRow_sub (e : Coordinates K) (H : ℕ) (p : Ideal (𝓞 K))
    [Fintype (𝓞 K ⧸ p)] (a b : ↥(cube e H) → ℂ) (z : 𝓞 K ⧸ p) :
    markedCubeRow e H p (a-b) z = markedCubeRow e H p a z - markedCubeRow e H p b z := by
  simp only [markedCubeRow,Pi.sub_apply,mul_sub,Finset.expect_sub_distrib]

theorem markedCubeRow_variable (e : Coordinates K) {H : ℕ} (hH : 0 < H)
    (p : Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ p)] (hp : p ≠ ⊥)
    {L c : ℝ} (hcap : (Ideal.absNorm p : ℝ) ≤ L * (H : ℝ)^dK)
    (hcount : ∀ z : 𝓞 K ⧸ p,
      ((Finset.univ.filter (fun x : ↥(cube e H) =>
        z = Ideal.Quotient.mk p (-x.val))).card : ℝ) ≤
      1 + c * (H : ℝ)^dK / (Ideal.absNorm p : ℝ))
    {G : ℝ} (hG : 0 ≤ G) (a : ↥(cube e H) → ℂ) (ha : ∀ x, ‖a x‖ ≤ G)
    (z : 𝓞 K ⧸ p) : ‖markedCubeRow e H p a z‖ ≤ (L+c+1) * G := by
  have hn : 0 < (Ideal.absNorm p : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hp)
  let N := (H : ℝ)^dK
  have hN : 0 < N := by unfold N; positivity
  have hcard : (Fintype.card ↥(cube e H) : ℝ) = N := by
    rw [Fintype.card_coe,card_cube,Nat.cast_pow]
  rw [markedCubeRow,Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,
    hcard,div_le_iff₀ hN]
  calc
    _ ≤ ((L+c) * N) * G + N * G := by
      refine marked_row_bound Finset.univ
        (fun x : ↥(cube e H) => Ideal.Quotient.mk p (-x.val)) a
        (fun _ => G) (fun x _ => ha x) z ?_ ?_
      · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard]
      · rw [ideal_quotient_card,Finset.sum_const,nsmul_eq_mul,← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hG
        refine (mul_le_mul_of_nonneg_left (hcount z) hn.le).trans ?_
        rw [mul_add,mul_one,mul_div_cancel₀ _ hn.ne',add_mul]
        exact add_le_add hcap le_rfl
    _ = (L+c+1) * G * N := by ring

theorem markedCubeRow_average (e : Coordinates K) (H : ℕ) (T : Finset (𝓞 K))
    [Nonempty ↥T] [∀ p : ↥T, Fintype (𝓞 K ⧸ Ideal.span ({p.val} : Set (𝓞 K)))]
    (a : ↥(cube e H) → ℂ) (n : 𝓞 K) :
    (𝔼 p : ↥T, markedCubeRow e H (Ideal.span {p.val}) a (Ideal.Quotient.mk _ n)) =
    𝔼 x : ↥(cube e H), ((markAt T (n+x.val) - 1 : ℝ) : ℂ) * a x := by
  simp only [markedCubeRow_mk,Ideal.mem_span_singleton]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [← Finset.expect_mul]
  refine congrArg (fun z : ℂ => z * a x) ?_
  have he : markAt T (n+x.val) - 1 =
      𝔼 p : ↥T, ((if p.val ∣ n + x.val then (Ideal.absNorm (Ideal.span {p.val}) : ℝ)
        else 0) - 1) := by
    simp only [markAt,mul_ite,mul_one,mul_zero,Finset.expect_sub_distrib,Fintype.expect_const]
  rw [he]
  simp only [Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast]

end SarnakK.OrdinaryLaw
