module

public import SarnakK.PrefixBridgeGroups
public import SarnakK.PrefixBridgeResidue
public import SarnakK.RowBridgeDrop

/-!
# Recovering a prefix group from its marked upper error

The lower bound d refers to the top prime norms. The coefficient
of the group is kept outside the integral, and the replacement loss
is charged only once when taking the prime average.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory PrimeTransfer RecordFit
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {ι : Type} {D : PrefixBundle e ι}
    {s : Finset ι} {μ ν : Measure (TimedOrbit K)} (B : PrefixGroup D s μ)
    {Ω Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)} {R : ℕ → ℝ} {U : Ultrafilter ℕ}

def PrefixGroup.base (y : Y) : ℝ :=
  B.W (readIdeal e B.q B.hq y.2) * B.L (readIdeal e B.p B.hp y.2)

theorem PrefixGroup.base_measurable : Measurable B.base := by
  let _ := timed_borel K
  have hs : Continuous (fun y : Y => y.2) := continuous_snd
  exact (((continuous_readIdeal e B.q B.hq B.W).comp hs).mul
    ((continuous_readIdeal e B.p B.hp B.L).comp hs)).measurable

theorem PrefixGroup.base_nonneg (y : Y) : 0 ≤ B.base y :=
  mul_nonneg (B.keep _) (B.pos _)

theorem PrefixGroup.base_cap : ∃ M : ℝ, ∀ y, B.base y ≤ M := by
  let _ := B.fq
  let _ := B.fp
  refine ⟨(∑ z, B.W z) * (∑ z, B.L z),?_⟩
  intro y
  exact mul_le_mul (Finset.single_le_sum (fun z _ => B.keep z) (Finset.mem_univ _))
    (Finset.single_le_sum (fun z _ => B.pos z) (Finset.mem_univ _))
    (B.pos _) (Finset.sum_nonneg (fun z _ => B.keep z))

theorem PrefixGroup.base_dilate (a : 𝓞 K)
    (hq : IsCoprime B.q (Ideal.span {a})) (hp : IsCoprime B.p (Ideal.span {a}))
    (hw : ∀ u : 𝓞 K ⧸ B.q, IsUnit u → ∀ z : 𝓞 K ⧸ B.q, B.W (u*z) = B.W z)
    (hl : ∀ u : 𝓞 K ⧸ B.p, IsUnit u → ∀ z : 𝓞 K ⧸ B.p, B.L (u*z) = B.L z) (y : Y) :
    B.base (timedDilate e a y) = B.base y := by
  simp only [base,timedDilate,readIdeal_dilateState,
    hw _ (prefix_unit hq),hl _ (prefix_unit hp)]

def PrefixGroup.top (T : Finset (𝓞 K)) (d : ℝ) (ν : Measure Y) : ℝ :=
  B.coeff * ((∫ y, markedError e T B.base B.C (prediction ν 0) y ∂ν) / d)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

set_option maxHeartbeats 1000000 in
theorem PrefixGroup.loss_le_top (T : Finset (𝓞 K))
    (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hb : volume (frontier Ω) = 0) (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν) (hΨ : Bornology.IsBounded Ψ)
    (hp : ∀ p ∈ T, Prime (Ideal.span {p})) (hs : ∀ p ∈ T, Ω ⊆ (timeMul e p) ⁻¹' Ψ)
    (hinv : ∀ p ∈ T, ∀ᵐ y ∂μ, B.base (timedDilate e p y) = B.base y)
    {d : ℝ} (hd : 0 < d) (hl : ∀ i : ↥T, d ≤ (Ideal.absNorm (principalRow T i) : ℝ)) :
    (𝔼 p : ↥T, B.loss p.val) ≤ B.top T d ν := by
  obtain ⟨M,hM⟩ := B.base_cap
  have he := h.drop_top hb hR hν hΨ T hp hs B.base_measurable B.base_nonneg hM
    B.meas B.bound hinv hd.le hl
  unfold loss top
  rw [← Finset.mul_expect]
  refine mul_le_mul_of_nonneg_left ((le_div_iff₀ hd).mpr ?_) B.nonneg
  rw [mul_comm]
  simpa only [base,square,mul_assoc] using he

set_option maxHeartbeats 1000000 in
theorem PrefixGroup.mean_fibre_le (T : Finset (𝓞 K)) [Nonempty ↥T]
    (h : TimedSamples e Ω R (U : Filter ℕ) μ) (hΩ : Bornology.IsBounded Ω)
    (hb : volume (frontier Ω) = 0) (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν) (hΨ : Bornology.IsBounded Ψ)
    (hp : ∀ p ∈ T, Prime (Ideal.span {p})) (hs : ∀ p ∈ T, Ω ⊆ (timeMul e p) ⁻¹' Ψ)
    (hinv : ∀ p ∈ T, ∀ᵐ y ∂μ, B.base (timedDilate e p y) = B.base y)
    {d : ℝ} (hd : 0 < d) (hl : ∀ i : ↥T, d ≤ (Ideal.absNorm (principalRow T i) : ℝ)) :
    (𝔼 p : ↥T, ∑ i ∈ s, ∫ y, D.windowError p.val μ i y ∂μ) ≤
      B.top T d ν + B.discard := by
  have ht := B.loss_le_top T h hb hR hν hΨ hp hs hinv hd hl
  refine (Finset.expect_le_expect (s := Finset.univ) (fun p : ↥T => fun _ =>
    B.fibre_le p.val h (h.stationary hΩ hb hR))).trans ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact add_le_add ht le_rfl

theorem prefix_group_sum_le {ι β P : Type} [Fintype ι] [Fintype β] [Fintype P]
    (g : ι → β) (E : P → β → ι → ℝ) (c : β → ℝ)
    (h : ∀ b, (𝔼 p, ∑ i ∈ Finset.univ.filter (fun i => g i = b), E p b i) ≤ c b) :
    (𝔼 p, ∑ i, E p (g i) i) ≤ ∑ b, c b := by
  have hm : ∀ i ∈ (Finset.univ : Finset ι), g i ∈ (Finset.univ : Finset β) :=
    fun _ _ => Finset.mem_univ _
  calc
    _ = 𝔼 p, ∑ b, ∑ i ∈ Finset.univ.filter (fun i => g i = b), E p b i := by
      refine Finset.expect_congr rfl fun p _ => ?_
      rw [← Finset.sum_fiberwise_of_maps_to hm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    _ ≤ _ := by
      rw [Finset.expect_sum_comm]
      exact Finset.sum_le_sum fun b _ => h b

set_option maxHeartbeats 1200000 in
theorem PrefixBundle.windowCost_le (D : PrefixBundle e ι) [Fintype ι] {β : Type} [Fintype β] (g : ι → β)
    (T : Finset (𝓞 K)) [Nonempty ↥T]
    {Ω Ψ : β → Set (Fin (Module.finrank ℚ K) → ℝ)}
    (ρ σ : β → FiniteMeasure Y)
    (G : ∀ b, PrefixGroup D (Finset.univ.filter fun i => g i = b) (ρ b : Measure Y))
    (h : ∀ b, TimedSamples e (Ω b) R (U : Filter ℕ) (ρ b : Measure Y))
    (hΩ : ∀ b, Bornology.IsBounded (Ω b)) (hb : ∀ b, volume (frontier (Ω b)) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (hσ : ∀ b, TimedSamples e (Ψ b) R (U : Filter ℕ) (σ b : Measure Y))
    (hΨ : ∀ b, Bornology.IsBounded (Ψ b))
    (hp : ∀ p ∈ T, Prime (Ideal.span {p})) (hs : ∀ b, ∀ p ∈ T, Ω b ⊆ (timeMul e p) ⁻¹' Ψ b)
    (hinv : ∀ b, ∀ p ∈ T, ∀ᵐ y ∂(ρ b : Measure Y),
      (G b).base (timedDilate e p y) = (G b).base y)
    {d : ℝ} (hd : 0 < d) (hl : ∀ i : ↥T, d ≤ (Ideal.absNorm (principalRow T i) : ℝ)) :
    (𝔼 p : ↥T, D.windowCost (fun i => ρ (g i)) p.val) ≤
      ∑ b, ((G b).top T d (σ b) + (G b).discard) := by
  exact prefix_group_sum_le g (fun p : ↥T => fun b i =>
    ∫ y, D.windowError p.val (ρ b) i y ∂(ρ b : Measure Y)) _
    (fun b => (G b).mean_fibre_le T (h b) (hΩ b) (hb b) hR (hσ b) (hΨ b)
      hp (hs b) (hinv b) hd hl)

end SarnakK.OrdinaryLaw
