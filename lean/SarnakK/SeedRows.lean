module

public import SarnakK.SeedCompression

/-!
# Indexing a compressed dictionary by a finite box

The weight may vanish at some sites. The active rows form a subset of
the box, and the denominator of the expectation is the full box size.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Sampling
open MeasureTheory
open scoped Classical BigOperators

variable {K I : Type} [DecidableEq K] [Field K] {J V : Finset K}
    [Fintype I] {a : I → K} {W : I → ℝ}

def Record.matches (r : Record J V) (a : I → K) (W : I → ℝ) : Prop :=
  r.active ⊆ Finset.univ.image a ∧
    ∀ i, (if a i ∈ r.active then r.ρ (a i) else 0) = W i / Fintype.card I

theorem Record.sum_rows (r : Record J V) (ha : Function.Injective a)
    (h : r.matches a W) (g : K → ℝ) :
    (∑ i ∈ r.active, r.ρ i * g i) = 𝔼 i, W i * g (a i) := by
  calc
    _ = ∑ i ∈ Finset.univ.image a, (if i ∈ r.active then r.ρ i else 0) * g i := by
      simp only [ite_mul,zero_mul,← Finset.sum_filter]
      rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr h.1]
    _ = _ := by
      rw [Finset.sum_image ha.injOn,Fintype.expect_eq_sum_div_card,Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [h.2 i, div_mul_eq_mul_div]

theorem Record.deviation_rows (r : Record J V) (ha : Function.Injective a)
    (h : r.matches a W) (F v : K → ℝ) :
    r.deviation F v = 𝔼 i, W i * (F (a i) - v (a i))^2 :=
  r.sum_rows ha h (fun k => (F k - v k)^2)

theorem Record.loss_rows (r : Record J V) (ha : Function.Injective a)
    (h : r.matches a W) (f : K → Bool) (F : K → ℝ) :
    r.loss f F = 𝔼 i, W i *
      (F (a i) - truncated (r.D (a i)) (fun d => r.a (a i) d f) (r.w (a i)))^2 :=
  r.sum_rows ha h (fun k => (F k - truncated (r.D k) (fun d => r.a k d f) (r.w k))^2)

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

omit [DecidableEq K] [Field K] in
theorem dictionary_restrict (a : I → K) {D : Finset (K → ℝ)} (hne : D.Nonempty)
    {cost err : ℝ} (hc : Real.log (2 * (D.card : ℝ)) ≤ cost)
    (hb : ∀ w ∈ D, ∀ i, |w i| ≤ 1) (v : X → K → ℝ) (hv : Measurable v)
    (hd : ∀ x, v x ∈ D) (F : X → I → ℝ) (W : X → I → ℝ)
    (he : (∫ x, 𝔼 i, W x i * (F x i - v x (a i))^2 ∂μ) ≤ err) :
    ∃ B : Finset (I → ℝ), B.Nonempty ∧ Real.log (2 * (B.card : ℝ)) ≤ cost ∧
      (∀ g ∈ B, ∀ i, |g i| ≤ 1) ∧
      ∃ g : X → I → ℝ, Measurable g ∧ (∀ x, g x ∈ B) ∧
        (∫ x, 𝔼 i, W x i * (F x i - g x i)^2 ∂μ) ≤ err := by
  let u (w : K → ℝ) := fun i => w (a i)
  have hn : (D.image u).Nonempty := hne.image _
  refine ⟨D.image u,hn,?_,?_,fun x i => v x (a i),
    measurable_pi_iff.mpr fun i => (measurable_pi_apply _).comp hv,
    fun x => Finset.mem_image_of_mem u (hd x),he⟩
  · have hp := Finset.card_pos.mpr hn
    have hs : ((D.image u).card : ℝ) ≤ D.card := by exact_mod_cast Finset.card_image_le
    exact (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))).trans hc
  · rintro g hg i
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hg
    exact hb w hw _

end SarnakK.Sampling
