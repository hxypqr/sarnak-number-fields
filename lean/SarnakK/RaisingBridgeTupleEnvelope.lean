module

public import SarnakK.RaisingBridgeTupleMax
public import SarnakK.HeckeBridgeMesh
public import SarnakK.RaisingBridgeTableCost

/-!
# Uniform envelopes for products of signed words

The maximal record for a residue profile is chosen among products
of pairs of net entries. The error of rounding a pair is estimated
against the positive density plus one, whose mean is exactly two.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.Ordered
open scoped Classical BigOperators ComplexConjugate
open RecordFit

variable {V I D : Type} [Fintype V] [Fintype I] [DecidableEq I] [Fintype D]
    {Z : I → Type} [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]
    {c t E δ : ℝ} {U : Set (V → ℂ)}

def statistic (x : V → ℝ) (f : V → ℂ) :=
  ‖∑ v, ((x v - 1 : ℝ) : ℂ) * f v‖

theorem statistic_near (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (f g : V → ℂ) (h : ∀ v, ‖f v-g v‖ ≤ δ) :
    statistic x f ≤ statistic x g + δ * ∑ v, (x v+1) := by
  let b (v : V) := ((x v-1:ℝ):ℂ)
  have hs : (∑ v, b v*f v) = (∑ v, b v*g v) + ∑ v, b v*(f v-g v) := by
    simp only [mul_sub,Finset.sum_sub_distrib,add_sub_cancel]
  unfold statistic
  rw [hs]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [norm_mul,mul_comm]
  have hb : ‖b v‖ ≤ x v + 1 := by
    rw [show b v = ((x v-1:ℝ):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [hx v],by linarith⟩
  exact mul_le_mul (h v) hb (norm_nonneg _) ((norm_nonneg _).trans (h v))

theorem product_envelope (x y : (∀ i, Z i) → V → ℝ)
    (hn : ∀ z v, 0 ≤ x z v) (hx : ∀ v, (𝔼 z, x z v) = 1)
    (hy : (𝔼 z, 𝔼 v, |x z v-y z v|) ≤ E)
    (hc : 0 ≤ c) (ht : 0 < t) (hs : t*c ≤ 1/2)
    (hl : ∀ i, ∀ z z', (∀ j, j ≠ i → z j = z' j) → (𝔼 v, |y z v-y z' v|) ≤ c)
    (net : SignedCover U D δ) (hu : ∀ f ∈ U, ∀ v, ‖f v‖ ≤ 1) (hd : 0 ≤ δ) :
    ∃ b : (∀ i, Z i) → ℝ, (∀ z, 0 ≤ b z) ∧
      (𝔼 z, b z) ≤ (Fintype.card V:ℝ) *
        (2*(noise (Fintype.card I) (Fintype.card (D × D)) c t + 2*E) + 4*δ) ∧
      ∀ z, ∀ f ∈ U, ∀ g ∈ U, statistic (x z) (fun v => f v * conj (g v)) ≤ b z := by
  have hin : Nonempty D := by
    obtain ⟨d,_⟩ := net.cover 0 (Or.inl rfl)
    exact ⟨d⟩
  let s z (a : D × D) := statistic (x z) (pairRecord net.word a)
  choose pick _ hpick using fun z => Finset.exists_max_image Finset.univ (s z)
    Finset.univ_nonempty
  let r z := ∑ v, (x z v+1)
  have hw (i v) : ‖net.word i v‖ ≤ 1 := (net.cost i).unit_bound hu v
  refine ⟨fun z => s z (pick z) + 2*δ*r z,?_,?_,?_⟩
  · intro z
    have hr : 0 ≤ r z := Finset.sum_nonneg fun v _ => add_nonneg (hn z v) zero_le_one
    exact add_nonneg (norm_nonneg _) (by positivity)
  · have ha := complex_deletion x y hx hy hc ht hs hl
      (pairRecord net.word) (pairRecord_unit hw) pick
    have hr : (𝔼 z, r z) = Fintype.card V * (2:ℝ) := by
      unfold r
      rw [Finset.expect_sum_comm]
      simp only [Finset.expect_add_distrib,hx,Fintype.expect_const,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,one_add_one_eq_two]
    rw [Finset.expect_add_distrib,← Finset.mul_expect,hr]
    exact (add_le_add ha le_rfl).trans_eq (by ring)
  intro z f hf g hg
  obtain ⟨a,ha⟩ := net.cover _ (Or.inr (Or.inl hf))
  obtain ⟨b,hb⟩ := net.cover _ (Or.inr (Or.inl hg))
  refine (statistic_near (x z) (hn z) _ (pairRecord net.word (a,b)) (δ := 2*δ) ?_).trans
    (add_le_add (hpick z (a,b) (Finset.mem_univ _)) le_rfl)
  intro v
  exact pair_close (hu _ hg _) (hw _ _) ((norm_sub_rev _ _).trans_le (ha v))
    ((norm_sub_rev _ _).trans_le (hb v))

end SarnakK.PrimeTransfer.Ordered
