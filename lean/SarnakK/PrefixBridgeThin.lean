module

public import SarnakK.LawEntropySlots
public import SarnakK.RowBridgeChebyshev

/-!
# A logarithmic bound for the last suffix coordinate

All cells contributing to a prescribed top prime have comparable
nominal norms. Applying the prime log bound to the disjoint union
of their labels pays for the logarithm in the sampling cost.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField CellLaw RecordFit
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] (S : EntropySlots K) (s : S.S)
local notation "dK" => Module.finrank ℚ K

theorem prefix_scaled_mass {L v m x a : ℝ}
    (hv : 0 < v) (hx : 0 < x) (ha : 0 ≤ a)
    (hl : L ≤ 2*x) (hm : v ≤ m) :
    L*v * (a/x/m) ≤ 2*a := by
  have hmp := hv.trans_le hm
  calc
    _ ≤ 2*x*m * (a/x/m) := by gcongr
    _ = _ := by field_simp

set_option maxHeartbeats 1600000 in
theorem EntropySlots.prefix_log_band
    (hp : ∀ l, (S.ideals l).IsPrime)
    (hc : Pairwise (fun i j => IsCoprime (S.ideals i) (S.ideals j)))
    {L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C) (f : S.J s → ℝ)
    (hf : ∀ j, 0 ≤ f j)
    (hs : ∀ j, 0 < f j → L ≤ 2 * S.x s j ∧ S.x s j ≤ 2 * L ∧
      f j ≤ C * Real.log (S.x s j)) :
    (∑ j, slotWeights (S.I s) (S.x s) j * f j) ≤
      (8 * C * (dK : ℝ) * Real.log 4) / S.v s := by
  let T := Finset.univ.filter (fun j => 0 < f j)
  let J := Σ j : ↥T, S.I s j.val
  let label : J → Labels S.J S.I := fun i => ⟨s,⟨i.1.val,i.2⟩⟩
  let p : J → Ideal (𝓞 K) := fun i => S.ideals (label i)
  have hi : Function.Injective label := by
    rintro ⟨⟨j,hj⟩,i⟩ ⟨⟨k,hk⟩,l⟩ h
    have he : (⟨j,i⟩ : Σ t, S.I s t) = ⟨k,l⟩ := eq_of_heq (Sigma.mk.inj h).2
    obtain ⟨rfl,rfl⟩ := Sigma.mk.inj he
    rfl
  have hpos (j : ↥T) : 0 < f j.val := (Finset.mem_filter.mp j.property).2
  have hupper (i) : (Ideal.absNorm (p i) : ℝ) ≤ 4*L := by
    change (Ideal.absNorm (S.p s i.1.val i.2) : ℝ) ≤ _
    rw [← ideal_quotient_card]
    exact (S.upper _ _ _).trans (by linarith only [(hs _ (hpos i.1)).2.1])
  have hlog := prime_log_budget p (fun i => hp (label i)) (fun _ _ h => hc (hi.ne h))
    (by positivity : 0 ≤ 4 * L)
    (fun i => Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (S.ne (label i)))) hupper
  have he : (∑ j, slotWeights (S.I s) (S.x s) j * f j) =
      ∑ j : ↥T, slotWeights (S.I s) (S.x s) j.val * f j.val := by
    rw [Finset.sum_coe_sort T (fun j => slotWeights (S.I s) (S.x s) j * f j)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j hj hn => ?_).symm
    have hz := le_of_not_gt (fun h => hn (Finset.mem_filter.mpr ⟨hj,h⟩))
    exact mul_eq_zero.mpr (Or.inr (hz.antisymm (hf j)))
  rw [he,le_div_iff₀ (S.mass_pos s),← mul_le_mul_iff_right₀ hL,mul_comm _ (S.v s),← mul_assoc]
  calc
    _ ≤ 2*C * ∑ i, Real.log (Ideal.absNorm (p i)) := by
      rw [Fintype.sum_sigma,Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hj := hs _ (hpos j)
      have hmass := prefix_scaled_mass (S.mass_pos s) (S.norm_pos s j.val)
        (Nat.cast_nonneg (Fintype.card (S.I s j.val))) hj.1 (S.mass_le s)
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right hmass (hf _)).trans ?_
      calc
        _ = ∑ _i : S.I s j.val, 2 * f j.val := by
          rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
          ring
        _ ≤ _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have hlow : S.x s j.val ≤ (Ideal.absNorm (p ⟨j,i⟩) : ℝ) := by
            change _ ≤ (Ideal.absNorm (S.p s j.val i) : ℝ)
            rw [← ideal_quotient_card]
            exact S.lower _ _ _
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hj.2.2.trans
            (mul_le_mul_of_nonneg_left (Real.log_le_log (S.norm_pos s j.val) hlow) hC))
              (by norm_num)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2*C)).trans_eq (by ring)

end SarnakK.OrdinaryLaw
