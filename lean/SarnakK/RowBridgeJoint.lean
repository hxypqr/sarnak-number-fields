module

public import SarnakK.TimedResidue
public import SarnakK.PublicObservation

/-!
# Public residues and top prime rows on the timed law

The residues at the top primes are read at their own moduli.
Coherence with the common CRT period is only an almost-everywhere
identity, supplied by the sample limit.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory RecordFit
open scoped Classical BigOperators BoundedContinuousFunction

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]
    {I : Type} [Fintype I] [DecidableEq I]
    {q : Ideal (𝓞 K)} [Fintype (𝓞 K ⧸ q)]
    {p : I → Ideal (𝓞 K)} [∀ i, Fintype (𝓞 K ⧸ p i)]

def readRows (e : Coordinates K) (p : I → Ideal (𝓞 K)) (hn : ∀ i, p i ≠ ⊥)
    (y : Y) (i : I) : 𝓞 K ⧸ p i :=
  readIdeal e (p i) (hn i) y.2

set_option maxHeartbeats 1000000 in
theorem TimedSamples.public_crt (h : TimedSamples e Ω R l μ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    (hq : q ≠ ⊥) (hn : ∀ i, p i ≠ ⊥) (hc : ∀ i, IsCoprime q (p i))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (g : (𝓞 K ⧸ q) → (∀ i, 𝓞 K ⧸ p i) → ℝ) :
    Integrable (fun y : Y => g (readIdeal e q hq y.2) (readRows e p hn y)) μ ∧
    (∫ y, g (readIdeal e q hq y.2) (readRows e p hn y) ∂μ) =
      μ.real Set.univ * (𝔼 b, 𝔼 z, g b z) := by
  let T := q ⊓ ⨅ i, p i
  let E := IdealLaw.crt q p hc hp
  let _ : Fintype (𝓞 K ⧸ T) := Fintype.ofEquiv _ E.symm
  have ht : T ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp
    ((Ideal.absNorm_ne_zero_iff T).mpr (inferInstance : Finite (𝓞 K ⧸ T)))
  let f (z : 𝓞 K ⧸ T) := g (E z).1 (E z).2
  have hq' : T ≤ q := inf_le_left
  have hp' (i : I) : T ≤ p i := inf_le_right.trans (iInf_le p i)
  have he (z : 𝓞 K ⧸ T) :
      f z = g (Ideal.Quotient.factor hq' z) (fun i => Ideal.Quotient.factor (hp' i) z) := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  have ha : (fun y : Y => f (readIdeal e T ht y.2)) =ᵐ[μ]
      fun y => g (readIdeal e q hq y.2) (readRows e p hn y) := by
    filter_upwards [h.readIdeal_factor ht hq hq',
      ae_all_iff.mpr (fun i => h.readIdeal_factor ht (hn i) (hp' i))] with y h₁ h₂
    rw [he,h₁]
    exact congrArg (g _) (funext h₂)
  let _ := timed_borel K
  let F : CompactOrbit K →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨_,continuous_readIdeal e T ht f⟩
  let G : Y →ᵇ ℝ := F.compContinuous ⟨Prod.snd,continuous_snd⟩
  have hi : Integrable (fun y : Y => f (readIdeal e T ht y.2)) μ :=
    BoundedContinuousFunction.integrable μ G
  refine ⟨hi.congr ha,(integral_congr_ae ha.symm).trans ?_⟩
  rw [timed_residue_integral e μ hs T ht f]
  exact congrArg (μ.real Set.univ * ·) (IdealLaw.joint q p hc hp g)

end SarnakK.OrdinaryLaw
