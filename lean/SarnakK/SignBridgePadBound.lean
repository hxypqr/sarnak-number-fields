module

public import SarnakK.SignBridgePad
public import SarnakK.SignBridgeAligned

/-!
# Uniform mean and descent for a padded word

The upper prime norm is controlled by the enlarged cube volume.
The row energy bound therefore has the same constant for all larger
sides, including the next dyadic side.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField Hecke WeightedDescent Filter Topology
open scoped Classical BigOperators NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Test" => (𝓞 K → ℂ)

theorem markAt_mean_larger (e : Coordinates K) (A : BallSupply K) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ P : ℕ in atTop, ∀ H ≥ P,
      ∀ n : 𝓞 K, (𝔼 i : ↥(cube e H), markAt (A.T P) (n+i.val)) ≤ M := by
  obtain ⟨c,hc,hrows⟩ := ideal_rows e
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hrows)
  refine ⟨5/4 + c,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0 : ℕ),
    eventually_atTop.mpr A.nonempty_tail] with P hP hp _ H hH n
  have hh := hp.trans_le hH
  unfold markAt
  rw [Finset.expect_comm]
  refine (Finset.expect_le_expect ?_).trans_eq (Fintype.expect_const _)
  intro a _
  let I := Ideal.span ({a.val} : Set (𝓞 K))
  have hI : I ≠ ⊥ := (A.bounds P _ a.property).1.ne_zero
  have hn : 0 < (Ideal.absNorm I : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have hr := hN H (hP.trans hH) (fun x : ↥(cube e H) => -x.val) (neg_cube_injective e H)
    (neg_cube_diameter e) I hI (Ideal.Quotient.mk I n)
  simp only [I,Ideal.Quotient.eq,sub_neg_eq_add,Ideal.mem_span_singleton] at hr
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_coe,card_cube,Nat.cast_pow,
    div_le_iff₀ (by positivity),← Finset.mul_sum,Finset.sum_boole]
  refine (mul_le_mul_of_nonneg_left hr hn.le).trans ?_
  change (Ideal.absNorm I : ℝ) * (1 + c * (H : ℝ)^dK / (Ideal.absNorm I : ℝ)) ≤ _
  rw [mul_add,mul_one,mul_div_cancel₀ _ hn.ne',add_mul]
  exact add_le_add ((A.bounds P _ a.property).2.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hH) _) (by positivity))) le_rfl

theorem padded_descent (e : Coordinates K) (Q : BallSupply K) {S : Set Test}
    (hS : ∀ φ ∈ S, ∀ j, ‖φ j‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ p : ℕ in atTop,
      ∀ B : Finset (𝓞 K), B.Nonempty →
      alignedBands e (paddedSide p) B (Q.T p) (padWord e p '' S) (δ / 2^dK) m ε →
        ∀ φ : 𝓞 K → Test, (∀ n, φ n ∈ S) →
          (∑ n ∈ B, markedSignSum e (Q.T p) p n (φ n)) ≤ B.card * δ := by
  obtain ⟨M,hM,h⟩ := markAt_mean_larger e Q
  have hd : (0:ℝ) < 2^dK := by positivity
  obtain ⟨m,ε,hε,hdes⟩ := row_descent_parameters hM (div_pos hδ hd)
  refine ⟨m,ε,hε,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with p hp hp' B hB hb φ hφ
  let H := paddedSide p
  let _ : Nonempty ↥B := hB.to_subtype
  let _ : Nonempty ↥(cube e H) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe,card_cube]
    exact pow_pos (hp'.trans_le (paddedSide_ge p)) _)
  let F := fun n x => padWord e p (φ n) x
  have hres := hdes (fun u : ↥B × ↥(cube e H) => markAt (Q.T p) (u.1.val + u.2.val))
    (fun u => weight .liouville (u.1.val + u.2.val))
    ((fun ψ : Test => fun x : ↥(cube e H) => ψ x.val) '' (padWord e p '' S))
    (fun _ => markAt_nonneg _ _) (fun _ => abs_weight_le_one _ _)
    (fun i => hp H (paddedSide_ge p) i.val)
    (by rintro _ ⟨_,⟨ψ,hψ,rfl⟩,rfl⟩ j; exact padWord_bounded e p (hS _ hψ) j.val) hb
    (fun i j => F i.val j.val)
    (fun i => Set.mem_image_of_mem _ (Set.mem_image_of_mem _ (hφ i.val)))
  have hmean : (𝔼 i : ↥B, markedSignSum e (Q.T p) H i.val (F i.val)) ≤ δ / 2^dK := by
    simp only [markedSignSum_subtype]
    exact hres
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_coe_sort B
    (fun n => markedSignSum e (Q.T p) H n (F n)),Fintype.card_coe] at hmean
  have hsum := (div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hB))).mp hmean
  refine (Finset.sum_le_sum (fun i _ => markedSignSum_pad e (Q.T p) hp' i (φ i))).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum hd.le).trans_eq (by
    rw [← mul_assoc,mul_div_cancel₀ _ hd.ne',mul_comm])

end SarnakK.OrdinaryLaw
