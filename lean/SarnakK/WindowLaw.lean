module

public import SarnakK.IdealLaw
public import SarnakK.IdealMoment
public import SarnakK.UniformResidue

/-!
# Conditioning on a public ideal class in ordinary windows

First fix the moduli, then let the window grow. The error is uniform
in the public class and in every bounded test of all new residues.
This transfers the exact product law to regular windows with their
original volume normalization, even if the region has density zero.
-/

@[expose] public section
noncomputable section
namespace SarnakK.IdealLaw
open Filter Topology
open scoped BigOperators Classical

variable {R I : Type} [CommRing R] [Fintype I] [DecidableEq I]
  {A : ℝ → Finset R} {W : ℝ → ℝ} (reg : RegularWindows A W)
  (q : Ideal R) (p : I → Ideal R) (hq : ∀ i, IsCoprime q (p i))
  (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
  [Fintype (R ⧸ q)] [∀ i, Fintype (R ⧸ p i)]

include reg hq hp

theorem window_uniform {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (a : R ⧸ q) (F : (∀ i, R ⧸ p i) → ℝ), (∀ z, |F z| ≤ B) →
      |(Fintype.card (R ⧸ q) : ℝ) * (∑ n ∈ A T, if Ideal.Quotient.mk q n = a then
        F (fun i => Ideal.Quotient.mk (p i) n) else 0) -
        ((A T).card : ℝ) * (𝔼 z, F z)| ≤ ε * W T := by
  let J := q ⊓ ⨅ i, p i
  let : Fintype (R ⧸ J) := Fintype.ofEquiv _ (crt q p hq hp).symm
  have hj : Function.Surjective (Ideal.Quotient.mk J).toAddMonoidHom :=
    fun z => ⟨Quotient.out z, Ideal.Quotient.mk_out z⟩
  have hb : 0 < (Fintype.card (R ⧸ q) : ℝ) * B := by positivity
  filter_upwards [reg.uniform_quotient _ hj hb hε] with T hT
  intro a F hF
  let g (x : R ⧸ J) := (Fintype.card (R ⧸ q) : ℝ) *
    (if (crt q p hq hp x).1 = a then F (crt q p hq hp x).2 else 0)
  have hg (x) : |g x| ≤ (Fintype.card (R ⧸ q) : ℝ) * B := by
    unfold g
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    split
    · exact hF _
    · simpa using hB.le
  have hmean : (𝔼 x, g x) = 𝔼 z, F z := by
    unfold g
    rw [← Finset.mul_expect]
    exact conditional q p hq hp a F
  have hmk (n : R) : g ((Ideal.Quotient.mk J).toAddMonoidHom n) =
      (Fintype.card (R ⧸ q) : ℝ) * (if Ideal.Quotient.mk q n = a then
        F (fun i => Ideal.Quotient.mk (p i) n) else 0) := by
    change g (Ideal.Quotient.mk J n) = _
    by_cases hn : Ideal.Quotient.mk q n = a <;> simp [g, J, hn]
  have h := hT g hg
  rw [Finset.sum_sub_distrib, hmean, Finset.sum_const, nsmul_eq_mul] at h
  simpa only [hmk, ← Finset.mul_sum] using h

/-- The test can depend on the scale and the entire residue vector.
There is no exchange of the modulus and window limits. -/
theorem window_conditional (a : R ⧸ q) (F : ℝ → (∀ i, R ⧸ p i) → ℝ)
    {B : ℝ} (hB : 0 < B) (hF : ∀ T z, |F T z| ≤ B) :
    Tendsto (fun T => (Fintype.card (R ⧸ q) : ℝ) *
      (∑ n ∈ A T, if Ideal.Quotient.mk q n = a then
        F T (fun i => Ideal.Quotient.mk (p i) n) else 0) / W T -
      ((A T).card : ℝ) / W T * (𝔼 z, F T z)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [reg.pos, window_uniform reg q p hq hp hB (half_pos hε)] with T hW hT
  rw [Real.dist_eq, sub_zero, div_mul_eq_mul_div, ← sub_div, abs_div, abs_of_pos hW,
    div_lt_iff₀ hW]
  exact (hT a (F T) (hF T)).trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hW)

/-- Transfer a one-sided bound from a residue envelope to every observable
that it dominates on the chosen public class. The observable itself need
not factor through any finite quotient. -/
theorem window_upper (a : R ⧸ q) (g : (∀ i, R ⧸ p i) → ℝ)
    {C ε : ℝ} (hg : (𝔼 z, g z) ≤ C) (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ f : R → ℝ, (∀ n, Ideal.Quotient.mk q n = a →
      f n ≤ g (fun i => Ideal.Quotient.mk (p i) n)) →
      (Fintype.card (R ⧸ q) : ℝ) *
        (∑ n ∈ A T, if Ideal.Quotient.mk q n = a then f n else 0) ≤
      ((A T).card : ℝ) * C + ε * W T := by
  let B := 1 + ∑ z, |g z|
  have hB : 0 < B := by unfold B; positivity
  have hb (z) : |g z| ≤ B :=
    (Finset.single_le_sum (f := fun x => |g x|) (fun x _ => abs_nonneg _)
      (Finset.mem_univ z)).trans (le_add_of_nonneg_left zero_le_one)
  filter_upwards [window_uniform reg q p hq hp hB he] with T hT
  intro f hf
  refine le_trans ?_ ((sub_le_iff_le_add'.mp (abs_le.mp (hT a g hb)).2).trans
    (add_le_add (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) le_rfl))
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun n _ => ?_
  split
  · exact hf n ‹_›
  · exact le_rfl

/-- Integrate a different envelope for each public class. Only the joint
mean of the envelopes is used. -/
theorem window_all (g : (R ⧸ q) → (∀ i, R ⧸ p i) → ℝ)
    {C ε : ℝ} (hg : (𝔼 b, 𝔼 z, g b z) ≤ C) (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ f : R → ℝ, (∀ n, f n ≤
      g (Ideal.Quotient.mk q n) (fun i => Ideal.Quotient.mk (p i) n)) →
      (∑ n ∈ A T, f n) ≤ ((A T).card : ℝ) * C + ε * W T := by
  let J := q ⊓ ⨅ i, p i
  let : Fintype (R ⧸ J) := Fintype.ofEquiv _ (crt q p hq hp).symm
  have hj : Function.Surjective (Ideal.Quotient.mk J).toAddMonoidHom :=
    fun z => ⟨Quotient.out z, Ideal.Quotient.mk_out z⟩
  let G (x : R ⧸ J) := g (crt q p hq hp x).1 (crt q p hq hp x).2
  have hm : (𝔼 x, G x) ≤ C := (joint q p hq hp g).le.trans hg
  let B := 1 + ∑ x, |G x|
  have hB : 0 < B := by unfold B; positivity
  have hb (x) : |G x| ≤ B :=
    (Finset.single_le_sum (f := fun y => |G y|) (fun y _ => abs_nonneg _)
      (Finset.mem_univ x)).trans (le_add_of_nonneg_left zero_le_one)
  filter_upwards [reg.uniform_quotient _ hj hB he] with T hT
  intro f hf
  have h := (abs_le.mp (hT G hb)).2
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
  refine le_trans ?_ ((sub_le_iff_le_add'.mp h).trans
    (add_le_add (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) le_rfl))
  refine Finset.sum_le_sum fun n _ => ?_
  change f n ≤ G (Ideal.Quotient.mk J n)
  simpa only [G, J, crt_mk] using hf n

/-- The alignment ideal can be strictly coarser than the public ideal.
The bounds are needed only for public residues above the chosen class.
In particular the public data may also record all earlier prime labels. -/
theorem window_aligned (m : Ideal R) [Fintype (R ⧸ m)] (hm : q ≤ m)
    (a : R ⧸ m) (g : (R ⧸ q) → (∀ i, R ⧸ p i) → ℝ) {C ε : ℝ}
    (hg : ∀ b, Ideal.Quotient.factor hm b = a → (𝔼 z, g b z) ≤ C) (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ f : R → ℝ, (∀ n, Ideal.Quotient.mk m n = a →
      f n ≤ g (Ideal.Quotient.mk q n) (fun i => Ideal.Quotient.mk (p i) n)) →
      (Fintype.card (R ⧸ m) : ℝ) *
        (∑ n ∈ A T, if Ideal.Quotient.mk m n = a then f n else 0) ≤
      ((A T).card : ℝ) * C + ε * W T := by
  let M := (Fintype.card (R ⧸ m) : ℝ)
  have hM : 0 < M := by unfold M; positivity
  let G (b : R ⧸ q) (z : ∀ i, R ⧸ p i) :=
    M * (if Ideal.Quotient.factor hm b = a then g b z else 0)
  have hG : (𝔼 b, 𝔼 z, G b z) ≤ C := by
    calc
      _ ≤ 𝔼 b, if Ideal.Quotient.factor hm b = a then M * C else 0 := by
        refine Finset.expect_le_expect fun b _ => ?_
        by_cases hb : Ideal.Quotient.factor hm b = a
        · simp only [G, ite_eq_left hb, ← Finset.mul_expect]
          exact mul_le_mul_of_nonneg_left (hg b hb) hM.le
        · simp [G, hb]
      _ = 𝔼 c, if c = a then M * C else 0 :=
        uniform_factor_mean _ (Ideal.Quotient.factor_surjective hm)
          (fun c => if c = a then M * C else 0)
      _ = C := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.sum_ite_eq' a (fun _ => M * C)]
        change M * C / M = C
        field_simp
  filter_upwards [window_all reg q p hq hp G hG he] with T hT
  intro f hf
  let u (n : R) := M * (if Ideal.Quotient.mk m n = a then f n else 0)
  have hu (n : R) : u n ≤
      G (Ideal.Quotient.mk q n) (fun i => Ideal.Quotient.mk (p i) n) := by
    simp only [u, G, Ideal.Quotient.factor_mk]
    apply mul_le_mul_of_nonneg_left _ hM.le
    by_cases hn : Ideal.Quotient.mk m n = a
    · simpa [hn] using hf n hn
    · simp [hn]
  simpa only [u, M, ← Finset.mul_sum] using hT u hu

end SarnakK.IdealLaw
