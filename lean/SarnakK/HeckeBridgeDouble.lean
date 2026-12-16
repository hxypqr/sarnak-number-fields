module

public import SarnakK.HeckeBridgeMax

/-!
# Two independent short bands and a single adaptive record

Clip the first mark before conditioning on it. Its second moment
controls the discarded part in mean. This avoids any union bound
over sites for the maximum number of hits.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {I I' V : Type} [Fintype I] [Fintype I'] [Fintype V]
    {Z : I → Type} {U : I' → Type}
    [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]
    [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)]
    {q : ∀ i, V → Z i} {r : ∀ i, V → U i}
    {a : I → ℝ} {b : I' → ℝ} {d e R : ℝ}

def pairError (q : ∀ i, V → Z i) (a : I → ℝ) (r : ∀ i, V → U i) (b : I' → ℝ)
    (z : ∀ i, Z i) (y : ∀ i, U i) (f : V → ℂ) : ℂ :=
  ∑ v, ((localMark q a z v * localMark r b y v - 1 : ℝ) : ℂ) * f v

def clipWave (q : ∀ i, V → Z i) (a : I → ℝ) (R : ℝ)
    (z : ∀ i, Z i) (f : V → ℂ) (v : V) : ℂ :=
  (min (localMark q a z v) R : ℝ) * f v

def clipTail (q : ∀ i, V → Z i) (a : I → ℝ) (r : ∀ i, V → U i) (b : I' → ℝ)
    (R : ℝ) (z : ∀ i, Z i) (y : ∀ i, U i) : ℝ :=
  ∑ v, (localMark q a z v - min (localMark q a z v) R) * (localMark r b y v + 1)

omit [Fintype V] in
theorem ShortBand.clip_bound (h : ShortBand q a d) (hR : 0 < R)
    (z : ∀ i, Z i) {f : V → ℂ} (hf : ∀ v, ‖f v‖ ≤ 1) (v : V) :
    ‖clipWave q a R z f v‖ ≤ R := by
  rw [clipWave,norm_mul,Complex.norm_real,Real.norm_of_nonneg (le_min (h.mark_nonneg z v) hR.le)]
  exact (mul_le_of_le_one_right (le_min (h.mark_nonneg z v) hR.le) (hf v)).trans
    (min_le_right _ _)

omit [∀ i, Nonempty (Z i)] in
theorem ShortBand.pair_bound (g : ShortBand r b e)
    (q : ∀ i, V → Z i) (a : I → ℝ) (R : ℝ)
    (z : ∀ i, Z i) (y : ∀ i, U i) {f : V → ℂ} (hf : ∀ v, ‖f v‖ ≤ 1) :
    ‖pairError q a r b z y f‖ ≤ ‖blockError q a z f‖ +
      ‖blockError r b y (clipWave q a R z f)‖ + clipTail q a r b R z y := by
  let Δ (v : V) := localMark q a z v - min (localMark q a z v) R
  have hΔ (v : V) : 0 ≤ Δ v := sub_nonneg.mpr (min_le_left _ _)
  have he : pairError q a r b z y f =
      blockError q a z f + blockError r b y (clipWave q a R z f) +
        ∑ v, (Δ v : ℂ) * ((localMark r b y v - 1 : ℝ) : ℂ) * f v := by
    unfold pairError blockError
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Δ,clipWave,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (hΔ v),Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (mul_nonneg (hΔ v) (abs_nonneg _)) (hf v)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (hΔ v)
  simpa only [abs_of_nonneg (g.mark_nonneg y v),abs_one] using abs_sub (localMark r b y v) 1

variable [DecidableEq I] [DecidableEq I']

theorem ShortBand.tail_mean (h : ShortBand q a d) (g : ShortBand r b e) (hR : 0 < R) :
    (𝔼 z, 𝔼 y, clipTail q a r b R z y) ≤ Fintype.card V * ((1 + d) / R * 2) := by
  unfold clipTail
  simp only [Finset.expect_sum_comm,← Finset.mul_expect,Finset.expect_add_distrib,
    Fintype.expect_const,g.mark_mean,← Finset.expect_mul,one_add_one_eq_two]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
    mul_le_mul_of_nonneg_right (h.clipped v hR) (by norm_num : (0:ℝ) ≤ 2))
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hh

variable {J : Type} [Fintype J] [Nonempty J]

theorem ShortBand.pair_max (h : ShortBand q a d) (g : ShortBand r b e)
    (f : J → V → ℂ) (hf : ∀ j v, ‖f j v‖ ≤ 1)
    {s t : ℝ} (hR : 0 < R) (hs : 0 < s) (ht : 0 < t)
    (hs' : s * d ≤ 1/2) (ht' : t * (e * R) ≤ 1/2)
    (pick : (∀ i, Z i) → (∀ i, U i) → J) :
    (𝔼 z, 𝔼 y, ‖pairError q a r b z y (f (pick z y))‖) ≤
      2 * maxCharge (Fintype.card V) (Fintype.card J) d 1 s +
      2 * maxCharge (Fintype.card V) (Fintype.card J) e R t +
      Fintype.card V * ((1 + d) / R * 2) := by
  have h₁ : (𝔼 z, 𝔼 y, ‖blockError q a z (f (pick z y))‖) ≤
      2 * maxCharge (Fintype.card V) (Fintype.card J) d 1 s := by
    rw [Finset.expect_comm]
    exact (Finset.expect_le_expect (fun y _ =>
      h.complex_max f hf zero_le_one hs (by simpa using hs') (fun z => pick z y))).trans_eq
        (Fintype.expect_const _)
  have h₂ : (𝔼 z, 𝔼 y, ‖blockError r b y (clipWave q a R z (f (pick z y)))‖) ≤
      2 * maxCharge (Fintype.card V) (Fintype.card J) e R t := by
    exact (Finset.expect_le_expect (fun z _ => g.complex_max
      (fun j => clipWave q a R z (f j)) (fun j => h.clip_bound hR z (hf j)) hR.le ht ht'
      (pick z))).trans_eq (Fintype.expect_const _)
  refine (Finset.expect_le_expect fun z _ => Finset.expect_le_expect fun y _ =>
    g.pair_bound q a R z y (hf (pick z y))).trans ?_
  simp only [Finset.expect_add_distrib]
  exact add_le_add (add_le_add h₁ h₂) (h.tail_mean g hR)

end SarnakK.RecordFit
