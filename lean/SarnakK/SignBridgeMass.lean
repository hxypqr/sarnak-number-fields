module

public import SarnakK.SignBridgeArithmetic
public import SarnakK.IdealErase
public import SarnakK.BallSupply

/-!
# Uniform energy of an aligned row

The bound is uniform in the starting point and applies before
averaging over prime labels. It follows from counting one coset in
the original cube. No asymptotic for the number of starts is needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology Hecke
open scoped NumberField BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem markAt_nonneg (T : Finset (𝓞 K)) (n : 𝓞 K) : 0 ≤ markAt T n := by
  refine Finset.expect_nonneg fun _ _ => ?_
  split <;> positivity

theorem markAt_mean_bound (e : Coordinates K) (A : BallSupply K) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ P : ℕ in atTop,
      ∀ n : 𝓞 K, (𝔼 i : ↥(cube e P), markAt (A.T P) (n+i.val)) ≤ M := by
  obtain ⟨c,hc,hrows⟩ := ideal_rows e
  obtain ⟨N,hN⟩ := A.nonempty_tail
  refine ⟨5/4 + c,by linarith,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hrows, eventually_gt_atTop (0 : ℕ),
    eventually_ge_atTop N] with P hrow hp hlarge n
  let _ := hN P hlarge
  unfold markAt
  rw [Finset.expect_comm]
  refine (Finset.expect_le_expect ?_).trans_eq (Fintype.expect_const _)
  intro a _
  let I := Ideal.span ({a.val} : Set (𝓞 K))
  have hI : I ≠ ⊥ := (A.bounds P _ a.property).1.ne_zero
  have hn : 0 < (Ideal.absNorm I : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have hr := hrow (fun x : ↥(cube e P) => -x.val) (neg_cube_injective e P)
    (neg_cube_diameter e) I hI (Ideal.Quotient.mk I n)
  simp only [I,Ideal.Quotient.eq,sub_neg_eq_add,Ideal.mem_span_singleton] at hr
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_coe,card_cube,Nat.cast_pow,
    div_le_iff₀ (by positivity),← Finset.mul_sum,Finset.sum_boole]
  refine (mul_le_mul_of_nonneg_left hr hn.le).trans ?_
  change (Ideal.absNorm I : ℝ) * (1 + c * (P : ℝ)^dK / (Ideal.absNorm I : ℝ)) ≤ _
  rw [mul_add,mul_one,mul_div_cancel₀ _ hn.ne',add_mul]
  exact add_le_add (A.bounds P _ a.property).2.2 le_rfl

end SarnakK.OrdinaryLaw
