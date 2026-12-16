module

public import SarnakK.HeckeBridgeCells
public import SarnakK.RaisingBridgeMoments

/-!
# Uniform diagonal bounds on substantial cells

For a fixed lower mass constant, the number of prime elements in every
eligible cell eventually dominates each polynomial in the dyadic index.
Thus even polylogarithmic costs in the pullback energy can be absorbed
in the diagonal. All thresholds are independent of the selected cell.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open Filter NumberField PrimeTransfer Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K}
    {i : ℕ} {ξ c : ℝ} {P : Finset (𝓞 K)}
local notation "dK" => Module.finrank ℚ K

theorem BallSupply.Cell.prime (h : A.Cell i ξ c P) :
    ∀ p ∈ P, Prime (Ideal.span {p}) := fun p hp => (A.bounds _ p (h.1 hp)).1

theorem BallSupply.Cell.inj (h : A.Cell i ξ c P) :
    Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P :=
  fun _ hp _ hq => A.inj _ (h.1 hp) (h.1 hq)

theorem BallSupply.Cell.comparable (h : A.Cell i ξ c P) :
    ∀ p ∈ P, ∀ q ∈ P, OrdinaryLaw.mass q ≤ 2 * OrdinaryLaw.mass p := by
  intro p hp q hq
  unfold OrdinaryLaw.mass
  have hn : 0 ≤ ((2^i : ℕ) : ℝ) ^ dK := by positivity
  linarith only [hn,(A.bounds _ p (h.1 hp)).2.1,(A.bounds _ q (h.1 hq)).2.2]

theorem BallSupply.Cell.card_lower (h : A.Cell i ξ c P) :
    c * (3/4) * ((2 : ℝ) ^ dK) ^ i ≤ (P.card : ℝ) * ((i : ℝ) + 1) := by
  let L := 3/4 * ((2^i : ℕ) : ℝ)^dK
  have hL : 0 < L := by unfold L; positivity
  have hm : realMass P ≤ (P.card : ℝ) / L := by
    calc
      _ ≤ ∑ _p ∈ P, 1 / L := by
        refine Finset.sum_le_sum fun p hp => div_le_div_of_nonneg_left zero_le_one hL ?_
        rw [normN,Complex.norm_natCast]
        exact (A.bounds _ p (h.1 hp)).2.1
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  have hb := (div_le_div_iff₀ (by positivity : 0 < (i : ℝ) + 1) hL).mp (h.2.2.1.trans hm)
  unfold L at hb
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm i,pow_mul,← mul_assoc] at hb
  exact hb

theorem BallSupply.cell_card_growth (A : BallSupply K) {c : ℝ} (hc : 0 < c)
    (C : ℝ) (k : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ ξ : ℝ, ∀ P, A.Cell i ξ c P →
      C * ((i : ℝ) + 1)^k ≤ (P.card : ℝ) := by
  let r := (2 : ℝ)^dK
  have hd : 0 < dK := Module.finrank_pos
  have hr : 1 < r := one_lt_pow₀ (by norm_num) hd.ne'
  have hr' : 0 < r := zero_lt_one.trans hr
  have ht := ((tendsto_pow_const_div_const_pow_of_one_lt (k+1) hr).comp
    (tendsto_add_atTop_nat 1)).const_mul (C * r)
  rw [mul_zero] at ht
  filter_upwards [(tendsto_order.mp ht).2 _ (by positivity : 0 < c * (3/4))] with i hi
  intro ξ P h
  have hb : C * ((i : ℝ) + 1)^(k+1) ≤ c * (3/4) * r^i := by
    change C * r * (((i+1 : ℕ) : ℝ)^(k+1) / r^(i+1)) < c * (3/4) at hi
    rw [Nat.cast_add,Nat.cast_one,← mul_div_assoc] at hi
    have hh := (div_lt_iff₀ (pow_pos hr' (i+1))).mp hi
    rw [pow_succ r] at hh
    apply le_of_mul_le_mul_right _ hr'
    linarith only [hh]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (i : ℝ) + 1)
  rw [mul_assoc,← pow_succ]
  exact hb.trans h.card_lower

theorem BallSupply.cell_card_threshold (A : BallSupply K) {c e : ℝ} (hc : 0 < c)
    (he : 0 < e) (G : ℝ) (k : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ ξ : ℝ, ∀ P, A.Cell i ξ c P →
      2 * (G * ((i : ℝ) + 1)^k)^2 ≤ e * (P.card : ℝ) := by
  filter_upwards [A.cell_card_growth hc (2 * G^2 / e) (k*2)] with i hi
  intro ξ P h
  have hb := hi ξ P h
  rw [div_mul_eq_mul_div,pow_mul,div_le_iff₀ he] at hb
  rw [mul_pow,mul_comm e,← mul_assoc]
  exact hb

theorem BallSupply.cell_weight_decay (A : BallSupply K) {c ε : ℝ} (hc : 0 < c)
    (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ ξ : ℝ, ∀ P, A.Cell i ξ c P →
      ∀ p ∈ P, PrimeTransfer.primeWeight P p * ((i : ℝ) + 1)^k ≤ ε := by
  filter_upwards [A.cell_card_growth hc (2 / ε) k] with i hi
  intro ξ P h p hp
  have hw := primeWeight_card h.2.1 h.prime h.comparable p hp
  refine (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ ((i : ℝ) + 1)^k)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr h.2.1) :
    (0 : ℝ) < P.card)]
  have hcard := hi ξ P h
  rw [div_mul_eq_mul_div,div_le_iff₀ hε] at hcard
  rw [mul_comm ε]
  exact hcard

end SarnakK.Hecke
