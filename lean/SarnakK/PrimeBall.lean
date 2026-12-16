module

public import SarnakK.PrimeRecovery
public import SarnakK.CitedInputs

/-!
# Full prime windows about the identity

The only counting input in this file is the fixed-modulus, fixed
convex open ball specialization of Mitsui's prime element theorem.
The ball is chosen before the scale. We include every prime element
in it, so the logarithmic asymptotic is never invoked on a thinning.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Set Filter Topology Frequency PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

def FullBall (T : ℕ → Finset (𝓞 K)) (r : ℝ) : Prop :=
  ∀ n y, y ∈ T n ↔ 0 < n ∧ Prime (Ideal.span {y}) ∧
    (n : ℝ)⁻¹ • arch K y ∈ Metric.ball (1 : V) r

/-- The modulus is the unit ideal. The weighted prime sum for the whole
dilated ball has a positive limit after division by the volume scale. -/
def MitsuiBalls (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∀ T : ℕ → Finset (𝓞 K),
    FullBall T r → LogPrimeAsymptotic T id

/-- A finite set of possible ratios can be excluded simultaneously
by taking a sufficiently small neighbourhood of one. -/
theorem exclude_unit_ratios (E : Finset (𝓞 K)ˣ) :
    ∃ U ∈ 𝓝 (1 : V), ∀ x ∈ U, ∀ y ∈ U, ∀ u ∈ E,
      x * arch K u.val = y → u = 1 := by
  have he (u : ↥E) : ∀ᶠ z : V × V in 𝓝 (1,1),
      z.1 * arch K u.val.val = z.2 → u.val = 1 := by
    by_cases h : u.val = 1
    · exact Eventually.of_forall fun _ _ => h
    have hn : (1 : V) * arch K u.val.val ≠ 1 := by
      rw [one_mul]
      intro heq
      apply h
      apply Units.ext
      apply IsFractionRing.injective (𝓞 K) K
      apply mixedEmbedding_injective K
      change arch K u.val.val = arch K 1
      rw [map_one,heq]
    have ho : IsOpen {z : V × V | z.1 * arch K u.val.val ≠ z.2} :=
      isOpen_ne_fun (continuous_fst.mul continuous_const) continuous_snd
    have ev : ∀ᶠ z : V × V in 𝓝 (1,1), z.1 * arch K u.val.val ≠ z.2 :=
      ho.mem_nhds hn
    exact ev.mono fun _ hz heq => (hz heq).elim
  have hall : ∀ᶠ z : V × V in 𝓝 (1,1), ∀ u : ↥E,
      z.1 * arch K u.val.val = z.2 → u.val = 1 := eventually_all.mpr he
  obtain ⟨U,hU,W,hW,hs⟩ := mem_nhds_prod_iff.mp hall
  refine ⟨U ∩ W,inter_mem hU hW,?_⟩
  intro x hx y hy u hu heq
  exact hs (show (x,y) ∈ U ×ˢ W from ⟨hx.1,hy.2⟩) ⟨u,hu⟩ heq

set_option maxHeartbeats 1000000 in
theorem small_prime_ball {U : Set V} (hU : U ∈ 𝓝 (1 : V)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Metric.ball (1 : V) r ⊆ U ∧
      ∃ T : ℕ → Finset (𝓞 K), FullBall T r ∧
      (∀ n, Set.InjOn (fun y : 𝓞 K => Ideal.span ({y} : Set (𝓞 K))) ↑(T n)) ∧
      ∀ n, ∀ y ∈ T n, (Ideal.absNorm (Ideal.span {y}) : ℝ) ∈
        Icc (3/4 * (n : ℝ) ^ Module.finrank ℚ K) (5/4 * (n : ℝ) ^ Module.finrank ℚ K) := by
  obtain ⟨W,hW,_,hs,_,hw⟩ := prime_bump hU (r := 3/4) (R := 5/4)
    (by norm_num) (by norm_num)
  obtain ⟨E,hE⟩ := primeWindow_units W hW (r := 3/4) (by norm_num) (fun z hz => (hs z hz).2.1)
  obtain ⟨A,hA,ha⟩ := exclude_unit_ratios E
  have hn : W 1 ≠ 0 := fun h => by rw [h,Complex.zero_re] at hw; exact lt_irrefl _ hw
  have hmem : Function.support W ∈ 𝓝 (1 : V) :=
    (isOpen_ne_fun W.continuous continuous_const).mem_nhds hn
  obtain ⟨s,hpos,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hmem hA)
  let r := min s (1/2)
  have hr : 0 < r := lt_min hpos (by norm_num)
  have hsub' : Metric.ball (1 : V) r ⊆ Function.support W ∩ A :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hsub
  let T (n : ℕ) := (primeWindow W hW (n : ℝ)).filter
    (fun y => (n : ℝ)⁻¹ • arch K y ∈ Metric.ball (1 : V) r)
  have hfull : FullBall T r := by
    intro n y
    unfold T
    rw [Finset.mem_filter,mem_primeWindow]
    constructor
    · exact fun h => ⟨Nat.cast_pos.mp h.1.1,h.1.2.1,h.2⟩
    · exact fun h => ⟨⟨Nat.cast_pos.mpr h.1,h.2.1,(hsub' h.2.2).1⟩,h.2.2⟩
  refine ⟨r,hr,lt_of_le_of_lt (min_le_right _ _) (by norm_num),
    fun z hz => (hs _ (hsub' hz).1).1,T,hfull,?_,?_⟩
  · intro n x hx y hy he
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp he
    have hx' := Finset.mem_filter.mp (show x ∈ T n from hx)
    have hy' := Finset.mem_filter.mp (show y ∈ T n from hy)
    have he' : u ∈ E := hE _ x hx'.1 u (hu.symm ▸ hy'.1)
    have heq : ((n : ℝ)⁻¹ • arch K x) * arch K u.val = (n : ℝ)⁻¹ • arch K y := by
      rw [smul_mul_assoc,← map_mul,hu]
    have hone := ha _ (hsub' hx'.2).2 _ (hsub' hy'.2).2 u he' heq
    simpa [hone] using hu
  · intro n y hy
    exact primeWindow_norm W hW (fun z hz => (hs z hz).2) (Finset.mem_filter.mp hy).1

end SarnakK.Hecke
