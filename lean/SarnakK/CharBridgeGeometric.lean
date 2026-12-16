module

public import SarnakK.CharBridgeParts

/-! # The cost of summing over all valuations above a modulus -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {q : Ideal (𝓞 K)}

theorem SmoothPart.expand (B : SmoothPart q) (hq : q ≠ ⊥) :
    (∏ p : ↥(ramifiedSet hq),
      p.val.asIdeal ^ multiplicity p.val.asIdeal B.val) = B.val := by
  let f := fun p : HeightOneSpectrum (𝓞 K) => p.asIdeal ^ multiplicity p.asIdeal B.val
  have supp : Function.mulSupport f ⊆ (ramifiedSet hq : Set _) := by
    intro p hp
    have hm : 0 < multiplicity p.asIdeal B.val :=
      Nat.pos_of_ne_zero fun h => hp (by simp [f,h])
    have hd := pow_dvd_of_le_multiplicity hm
    rw [pow_one] at hd
    exact (mem_ramifiedSet hq p).mpr (B.property.2 p hd)
  rw [Finset.prod_coe_sort (ramifiedSet hq) f]
  exact (finprod_eq_finsetProd_of_mulSupport_subset f supp).symm.trans
    (Ideal.finprod_heightOneSpectrum_pow_multiplicity B.property.1)

private theorem prime_decay (p : HeightOneSpectrum (𝓞 K)) :
    (Ideal.absNorm p.asIdeal : ℝ)^(-(15/16:ℝ)) ≤ 3/4 := by
  have h : (2:ℝ) ≤ Ideal.absNorm p.asIdeal := by
    have h₀ := mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot
    have h₁ := mt Ideal.absNorm_eq_one_iff.mp p.isPrime.ne_top
    exact_mod_cast (show 2 ≤ Ideal.absNorm p.asIdeal by omega)
  refine (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<2) h (by norm_num :
    -(15/16:ℝ) ≤ 0)).trans ?_
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by norm_num : -(15/16:ℝ) ≤ -(1/2))).trans ?_
  rw [Real.rpow_neg (by norm_num),← Real.sqrt_eq_rpow,inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]

def SmoothPart.cost (B : SmoothPart q) := (Ideal.absNorm B.val : ℝ)^(-(15/16:ℝ))

theorem SmoothPart.cost_nonneg (B : SmoothPart q) : 0 ≤ B.cost := by unfold cost; positivity

theorem SmoothPart.cost_le (B : SmoothPart q) (hq : q ≠ ⊥) :
    B.cost ≤ ∏ p : ↥(ramifiedSet hq), (3/4:ℝ)^multiplicity p.val.asIdeal B.val := by
  unfold cost
  conv_lhs => rw [← B.expand hq]
  rw [map_prod,Nat.cast_prod,← Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _)]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_
  intro p _
  rw [map_pow,Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _),mul_comm,
    Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  exact pow_le_pow_left₀ (by positivity) (prime_decay p.val) _

private theorem geom_fin (N : ℕ) : (∑ j : Fin N, (3/4:ℝ)^j.val) ≤ 4 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (3/4:ℝ)^j),geom_sum_eq (by norm_num)]
  have h : 0 ≤ (3/4:ℝ)^N := by positivity
  ring_nf
  linarith

theorem smoothPart_sum (hq : q ≠ ⊥) :
    Summable (SmoothPart.cost (q := q)) ∧
    (∑' B : SmoothPart q, B.cost) ≤ (Ideal.absNorm q : ℝ)^2 := by
  let I := ↥(ramifiedSet hq)
  let m := fun (B : SmoothPart q) (p : I) => multiplicity p.val.asIdeal B.val
  have hb (E : Finset (SmoothPart q)) : (∑ B ∈ E, B.cost) ≤ (Ideal.absNorm q : ℝ)^2 := by
    let N := (∑ B ∈ E, ∑ p : I, m B p) + 1
    have hm (B : ↥E) (p : I) : m B.val p < N :=
      Nat.lt_succ_of_le ((Finset.single_le_sum (f := m B.val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)).trans
        (Finset.single_le_sum (f := fun A => ∑ i, m A i) (fun _ _ => Nat.zero_le _) B.property))
    let j : ↥E → I → Fin N := fun B p => ⟨m B.val p,hm B p⟩
    have hj : Function.Injective j := by
      intro B C he
      apply Subtype.ext
      apply Subtype.ext
      rw [← B.val.expand hq,← C.val.expand hq]
      refine Finset.prod_congr rfl ?_
      intro p _
      exact congrArg (fun n => p.val.asIdeal ^ n) (congrArg Fin.val (congrFun he p))
    let w := fun a : I → Fin N => ∏ p, (3/4:ℝ)^(a p).val
    rw [← Finset.sum_coe_sort E SmoothPart.cost]
    calc
      _ ≤ ∑ B : ↥E, w (j B) := Finset.sum_le_sum fun B _ => B.val.cost_le hq
      _ = ∑ a ∈ Finset.univ.image j, w a := (Finset.sum_image hj.injOn).symm
      _ ≤ ∑ a, w a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => by unfold w; positivity)
      _ = ∏ _p : I, ∑ i : Fin N, (3/4:ℝ)^i.val :=
        (Fintype.prod_sum (fun (_ : I) (i : Fin N) => (3/4:ℝ)^i.val)).symm
      _ ≤ ∏ _p : I, (4:ℝ) := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => geom_fin N)
      _ = ((2:ℝ)^(ramifiedSet hq).card)^2 := by
        rw [Finset.prod_const,Finset.card_univ,Fintype.card_coe,← pow_mul,mul_comm,pow_mul]
        norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (ramifiedSet_cost hq) _
  exact ⟨summable_of_sum_le SmoothPart.cost_nonneg hb,
    Real.tsum_le_of_sum_le SmoothPart.cost_nonneg hb⟩

end SarnakK.Hecke
