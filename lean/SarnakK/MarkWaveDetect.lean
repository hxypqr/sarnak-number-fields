module

public import SarnakK.MarkWaveStrong
public import SarnakK.MarkWaveExceptions

/-!
# Detecting a normalized residual

A large residual has many correlated rows. All that is needed of
the witness construction is that it detects a bounded function with
that much correlation on single rows. The cost-one competitors and
the distribution of their coefficients are absent from this input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open scoped Classical BigOperators

variable {D V : Type} {R : D → Type} {q : ∀ d, V → R d}
    {U : ∀ d r, Set (Slice q d r → ℂ)} {B W : Set (V → ℂ)} {t τ : ℝ}

def Restricts (q : ∀ d, V → R d) (U : ∀ d r, Set (Slice q d r → ℂ))
    (B : Set (V → ℂ)) : Prop :=
  ∀ d r, ∀ b ∈ B, WaveCost (U d r) 1 (sliceWord q d r b)

theorem Restricts.half (h : Restricts q U B) (d : D) (r : R d) {f a : V → ℂ}
    (hf : WaveCost (U d r) 1 (sliceWord q d r f)) (ha : WaveCost B 1 a) :
    WaveCost (U d r) 1 (sliceWord q d r ((1/2:ℝ) • (f-a))) := by
  let T : (V → ℂ) →ₗ[ℝ] (Slice q d r → ℂ) :=
    { toFun := sliceWord q d r, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  have hb := ha.map T zero_le_one (h d r)
  have hc := (hf.sub hb).scale (1/2)
  norm_num at hc
  exact hc

variable [Fintype D] {p : D → ℝ}

theorem half_sum (hs : ∑ d, p d = 1) (f : D → V → ℂ) (a : V → ℂ) :
    ∑ d, p d • ((1/2:ℝ) • (f d-a)) = (1/2:ℝ) • ((∑ d, p d • f d)-a) := by
  simp_rw [smul_comm (p _) (1/2:ℝ)]
  rw [← Finset.smul_sum]
  simp_rw [smul_sub (p _),Finset.sum_sub_distrib,← Finset.sum_smul,hs,one_smul]

variable [Fintype V]

theorem half_energy (C a : V → ℂ) :
    energy ((1/2:ℝ) • (C-a)) = energy (a-C) / 4 := by
  rw [energy,energy,Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Pi.smul_apply,Pi.sub_apply,Pi.sub_apply,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<1/2),norm_sub_rev]
  ring

variable [∀ d, Fintype (R d)]

def Probe (q : ∀ d, V → R d) (p : D → ℝ) (U : ∀ d r, Set (Slice q d r → ℂ))
    (W : Set (V → ℂ)) (t τ : ℝ) : Prop :=
  ∀ F, unit F →
    t/8 * Fintype.card V < total p (marked q (strong q U F (t/8))) →
      ∃ w ∈ W, unit w ∧ τ/2 * Fintype.card V ≤ score F w

theorem Probe.detect (h : Probe q p U W t τ) (hr : Restricts q U B) (ht : 0 ≤ t)
    (hp : ∀ d, 0 ≤ p d) (hs : ∑ d, p d = 1) (hu : ∀ d r, ∀ f ∈ U d r, unit f)
    (f : D → V → ℂ) (hf : ∀ d r, WaveCost (U d r) 1 (sliceWord q d r (f d))) :
    Detect B W (∑ d, p d • f d) t τ := by
  intro a ha he
  let g := fun d => (1/2:ℝ) • (f d-a)
  have hg : ∀ d r, WaveCost (U d r) 1 (sliceWord q d r (g d)) :=
    fun d r => hr.half d r (hf d r) ha
  have h₁ : 2*(t/8) * Fintype.card V < energy (∑ d, p d • g d) := by
    unfold g
    rw [half_sum hs,half_energy]
    linarith only [he]
  obtain ⟨w,hw,hu',hw'⟩ := h _ (direction_unit hp hs hu hg)
    (strong_density (by positivity : 0 ≤ t/8) hp hs hu hg h₁)
  refine ⟨w,hw,hu',?_⟩
  unfold g at hw'
  rw [half_sum hs,score_scale] at hw'
  linarith only [hw']

theorem directional [Nonempty V] (h : Probe q p U W t τ) (hl : LiftTest q p U B W τ)
    (hr : Restricts q U B) (ht : 0 ≤ t) (hτ : 0 < τ)
    (hp : ∀ d, 0 ≤ p d) (hs : ∑ d, p d = 1)
    (hu : ∀ d r, ∀ f ∈ U d r, unit f) (hb : ∀ b ∈ B, unit b) :
    DirectionalApproximation q p U B t := fun f hf =>
  (h.detect hr ht hp hs hu f hf).fit hτ hb (hl.compare hτ hp hs hu f hf)

end SarnakK.PrimeTransfer.MarkWave
