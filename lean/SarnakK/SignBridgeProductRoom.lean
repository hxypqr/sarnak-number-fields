module

public import SarnakK.SignBridgeIntegerLabels
public import SarnakK.TowerCosts

/-!
# Absorbing the product of a short family of rational moduli
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem dyadic_room {a i : ℕ} (hi : (2*a)^2 ≤ i) : (i+1)^a ≤ 2^i := by
  let b := Nat.sqrt i
  have hb : 2*a ≤ b := Nat.le_sqrt.mpr (by simpa only [sq] using hi)
  have hc : i < (b+1)*(b+1) := Nat.sqrt_lt.mp (Nat.lt_succ_self _)
  have hd : b+1 ≤ 2^b := Nat.lt_two_pow_self
  calc
    _ ≤ ((2^b)^2)^a := Nat.pow_le_pow_left
      (Nat.le_trans hc (by rw [sq]; exact Nat.mul_le_mul hd hd)) _
    _ = 2^(b*(2*a)) := by rw [← pow_mul,← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left b hb).trans (Nat.sqrt_le _))

theorem product_room {i B h : ℕ} (hi : (2*(20*dK*B+1))^2 ≤ i)
    (hl : 0 < h) (hu : h ≤ (i+1)^19) (j : Fin B → ℕ) (hj : ∀ b, j b ≤ 2*h) :
    2 * (∏ b, Ideal.absNorm (Ideal.span ({(j b:𝓞 K)} : Set (𝓞 K)))) ≤ 2^i*h := by
  have hi' : 2 ≤ i+1 := by nlinarith only [hi,Nat.zero_le (20*dK*B)]
  have hb (b : Fin B) : Ideal.absNorm (Ideal.span ({(j b:𝓞 K)} : Set (𝓞 K))) ≤
      ((i+1)^20)^dK := by
    rw [Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank]
    apply Nat.pow_le_pow_left
    exact (hj b).trans ((Nat.mul_le_mul hi' hu).trans_eq (pow_succ' _ 19).symm)
  have ht := Finset.prod_le_prod (s := Finset.univ) (fun b _ => hb b)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul,← pow_mul,← mul_assoc] at ht
  exact (Nat.mul_le_mul hi' ht).trans (((pow_succ' _ _).symm.le.trans
    (dyadic_room hi)).trans (Nat.le_mul_of_pos_right _ hl))

theorem factorial_tower {B : ℕ → ℕ} (hB : TowerBound B) :
    TowerBound (fun n => (B n).factorial) := by
  exact (hB.variable_pow hB).mono fun n => Nat.factorial_le_pow _

set_option maxHeartbeats 700000 in
theorem choose_label (e : Coordinates K) {l J R h i : ℕ}
    (hl : 0 < l) (hJ : 0 < J) (hR : 0 < R)
    (hi : (2*(20*dK*(J^l)+1))^2 ≤ i) (hlo : 0 < h) (hhi : h ≤ (i+1)^19)
    (hr : R*((J^l+1)*(J^l).factorial) ≤ h)
    (f : 𝓞 K → ℂ) (hf : ∀ x ∈ cube e (2^i*h), ‖f x‖ ≤ 1) :
    ∃ j : ℕ, 0 < j ∧ h ≤ j*R ∧ j*R ≤ 2*h ∧ ∃ _inst : Fintype (LatticeClass (j:𝓞 K)),
      sliceAverage (cube e (2^i*h)) (j:𝓞 K) l f ≤
        ((6:ℝ)^dK)^(2^l:ℕ) * (complexBoxUniformity (cube e (2^i*h)) l f ^ (2^l:ℕ) +
          (l:ℝ) / J) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨j,hj,hc⟩ := integer_labels _ _ _ hR hr
  let a (b : Fin (J^(n+1))) := (j b : 𝓞 K)
  let inst (b : Fin (J^(n+1))) : Fintype (LatticeClass (a b)) :=
    @Fintype.ofFinite _ (modRing_finite K (hj b).1)
  have ht := product_room (K := K) hi hlo hhi j
    (fun b => (Nat.le_mul_of_pos_right _ hR).trans (hj b).2.2)
  have hg := sliceAverage_batch (n := n) hJ e a (Fintype.card_fin _)
    (fun b => Nat.cast_ne_zero.mpr (hj b).1.ne') (fun b d h => coprime_spans (hc h)) ht f hf
  have : Nonempty (Fin (J^(n+1))) := ⟨⟨0,by positivity⟩⟩
  obtain ⟨b,_,hb⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hg
  refine ⟨j b,(hj b).1,(hj b).2.1,(hj b).2.2,inst b,?_⟩
  rw [Nat.cast_succ]
  exact hb

end SarnakK.PrimeTransfer.MarkWave.Short
