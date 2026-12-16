module

public import SarnakK.PrefixBridgeFrame
public import SarnakK.PrefixBridgeBudget

/-!
# Counting all prefix paths and bounding their common period

For each record, the product ideal remembers the initial divisor and
each selected label. Thus we count the entire set of paths at once
using the number field ideal counting theorem. Each label divides
one of the realized products, so the very same norm bound controls
the cost of reading the joint residue for the exclusion weights.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

def PrefixIdealBound (K : Type) [Field K] [NumberField K] (C : ℝ) : Prop :=
    ∀ {ι : Type} [Fintype ι] (P : ι → Ideal (𝓞 K)),
      Function.Injective P → ∀ X : ℝ, 1 ≤ X →
      (∀ i, (Ideal.absNorm (P i) : ℝ) ≤ X) → (Fintype.card ι : ℝ) ≤ C * X

theorem prefix_ideal_count (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ PrefixIdealBound K C := by
  let c := NumberField.dedekindZeta_residue K
  have hc : 0 < c := NumberField.dedekindZeta_residue_pos K
  have ht : Tendsto
      (fun s : ℝ => (Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ s} : ℝ) / s)
      atTop (𝓝 c) := NumberField.Ideal.tendsto_norm_le_div_atTop K
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (show c < c+1 by linarith)))
  have hm : 1 ≤ max 1 M := le_max_left _ _
  refine ⟨(c+1)*max 1 M,one_le_mul_of_one_le_of_one_le (by linarith) hm,?_⟩
  intro ι _ P hi X hx hn
  let y := max 1 M * X
  have hxy : X ≤ y := le_mul_of_one_le_left (by linarith) hm
  have hy : 0 < y := zero_lt_one.trans_le (hx.trans hxy)
  have hmy : M ≤ y := (le_max_right _ _).trans (le_mul_of_one_le_right (by linarith) hx)
  have hf : Finite {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ y} := by
    simp_rw [← Nat.le_floor_iff hy.le]
    exact Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) _
  have hcard : Fintype.card ι ≤ Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ y} := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun i => ⟨P i,(hn i).trans hxy⟩) ?_
    exact fun _ _ he => hi (congrArg Subtype.val he)
  rw [mul_assoc]
  exact (Nat.cast_le.mpr hcard).trans ((div_lt_iff₀ hy).mp (hM y hmy)).le

omit [NumberField K] in
theorem prefix_label_injective {ι : Type} (P : ι → Ideal (𝓞 K))
    [∀ t, Nontrivial (𝓞 K ⧸ P t)]
    (hpair : Pairwise (fun i j => IsCoprime (P i) (P j))) : Function.Injective P := by
  intro i j h
  by_contra hij
  have hp : P i ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  exact hp (Ideal.isUnit_iff.mp ((hpair hij).isUnit_of_dvd (dvd_of_eq h)))

theorem prefix_log_cover {C H x : ℝ} (hc : 0 < C) (hh : 1 ≤ H)
    (hx : 0 < x) (hl : x ≤ C*H) :
    Real.log x ≤ (2*C+1) * Real.log (2*H) := by
  refine (Real.log_le_log hx hl).trans ?_
  have hh' : 0 < H := zero_lt_one.trans_le hh
  rw [Real.log_mul hc.ne' hh'.ne']
  have ht := Real.log_le_log hh' (show H ≤ 2*H by linarith)
  linarith only [ht,Real.log_le_sub_one_of_pos hc,
    mul_le_mul_of_nonneg_left (prefix_scaled_log hh) hc.le]

theorem prefix_log_intersection {a b : Ideal (𝓞 K)} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    Real.log (Ideal.absNorm (a ⊓ b)) ≤ Real.log (Ideal.absNorm a) + Real.log (Ideal.absNorm b) := by
  have hab : a ⊓ b ≠ ⊥ := fun h => (mul_ne_zero ha hb) (bot_unique (Ideal.mul_le_inf.trans h.le))
  have hu : a ⊔ b ≠ ⊥ := fun h => ha (bot_unique (le_sup_left.trans h.le))
  have hz : (0 : ℝ) < Ideal.absNorm (a ⊓ b) :=
    Nat.cast_pos.mpr (Nat.pos_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hab))
  have hp (I : Ideal (𝓞 K)) (hi : I ≠ ⊥) : (Ideal.absNorm I : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hi)
  rw [← Real.log_mul (hp a ha) (hp b hb)]
  refine Real.log_le_log hz ?_
  have hl : Ideal.absNorm (a ⊓ b) ≤ Ideal.absNorm a * Ideal.absNorm b := by
    rw [← map_mul,← Ideal.sup_mul_inf,map_mul]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hu))
  exact_mod_cast hl

theorem prefix_log_period {ι : Type} [Fintype ι] (P : ι → Ideal (𝓞 K))
    (hp : ∀ i, P i ≠ ⊥) (hpair : Pairwise (fun i j => IsCoprime (P i) (P j))) :
    Real.log (Ideal.absNorm (⨅ i, P i)) = ∑ i, Real.log (Ideal.absNorm (P i)) := by
  have he : ∏ i, P i = ⨅ i, P i := by
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (J := P) (s := Finset.univ)
      (fun _ _ _ _ h => hpair h)
  rw [← he,map_prod,Nat.cast_prod,Real.log_prod]
  exact fun i _ => Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (hp i))

theorem prefix_period_budget {ι : Type} [Fintype ι] (P : ι → Ideal (𝓞 K))
    (hp : ∀ i, P i ≠ ⊥) (hpair : Pairwise (fun i j => IsCoprime (P i) (P j)))
    {C H : ℝ} (hc : 0 < C) (hh : 1 ≤ H)
    (hcard : (Fintype.card ι : ℝ) ≤ C*H) (hn : ∀ i, (Ideal.absNorm (P i) : ℝ) ≤ C*H) :
    Real.log (Ideal.absNorm (⨅ i, P i)) ≤ C*(2*C+1) * (H*Real.log (2*H)) := by
  rw [prefix_log_period P hp hpair]
  have h (i) := prefix_log_cover hc hh
    (Nat.cast_pos.mpr (Nat.pos_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (hp i)))) (hn i)
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity)
    (Real.log_nonneg (show 1 ≤ 2*H by linarith)))).trans_eq ?_
  ring


theorem PrefixIdealBound.period {C : ℝ} (h : PrefixIdealBound K C)
    {ι : Type} [Fintype ι] (P : ι → Ideal (𝓞 K))
    [∀ t, Nontrivial (𝓞 K ⧸ P t)] (hp : ∀ t, P t ≠ ⊥)
    (hpair : Pairwise (fun i j => IsCoprime (P i) (P j))) {B H : ℝ}
    (hc : 1 ≤ C) (hb : 1 ≤ B) (hh : 1 ≤ H) (hn : ∀ i, (Ideal.absNorm (P i) : ℝ) ≤ B*H) :
    Real.log (Ideal.absNorm (⨅ t, P t)) ≤ (C*B)*(2*(C*B)+1) * (H*Real.log (2*H)) := by
  have bh := one_le_mul_of_one_le_of_one_le hb hh
  have cb := one_le_mul_of_one_le_of_one_le hc hb
  refine prefix_period_budget P hp hpair (zero_lt_one.trans_le cb) hh ?_ ?_
  · rw [mul_assoc]
    exact h P (prefix_label_injective P hpair) _ bh hn
  · intro i
    rw [mul_assoc]
    exact (hn i).trans (le_mul_of_one_le_left (zero_le_one.trans bh) hc)

theorem prefix_alignment_log {L : ℕ} (hl : 0 < L) {Z H B : ℝ}
    (hz : 1 ≤ Z) (hh : 1 ≤ H) (hb : 0 < B)
    (hn : (L : ℝ)^Module.finrank ℚ K ≤ B*(Z*H)) :
    Real.log (Ideal.absNorm (Ideal.span ({(L : 𝓞 K)} : Set (𝓞 K)))) ≤
      (2*B+1)*Real.log (2*Z*H) := by
  rw [Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank,Nat.cast_pow,mul_assoc 2 Z H]
  exact prefix_log_cover hb (one_le_mul_of_one_le_of_one_le hz hh) (by positivity) hn

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    {J : S → Type} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]

variable {P : Labels J I → Ideal (𝓞 K)} {m : A → Ideal (𝓞 K)} (F : PrefixFrame P m)
    [∀ t, Nontrivial (𝓞 K ⧸ P t)] [∀ s j, Nontrivial (I s j)]

omit [∀ s, DecidableEq (J s)] [∀ s j, DecidableEq (I s j)] in
theorem PrefixFrame.budget {C B H : ℝ} (h : PrefixIdealBound K C)
    (hc : 1 ≤ C) (hb : 1 ≤ B) (hh : 1 ≤ H) (hm : Function.Injective m)
    (hn : ∀ u, (Ideal.absNorm (Ideal.span {F.d u}) : ℝ) ≤ B*H) :
    (Fintype.card (PrefixPath A I) : ℝ) ≤ (C*B)*H ∧
    Real.log (Ideal.absNorm (⨅ t, P t)) ≤ (C*B)*(2*(C*B)+1) * (H*Real.log (2*H)) := by
  refine ⟨?_,h.period P F.nz F.pair hc hb hh (F.label_le hn)⟩
  rw [mul_assoc]
  exact h _ (F.ideal_injective hm) _ (one_le_mul_of_one_le_of_one_le hb hh) hn

end SarnakK.OrdinaryLaw
