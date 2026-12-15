module

public import SarnakK.ExteriorLimit
public import SarnakK.SeparatedTests
public import SarnakK.MixedRecovery

/-!
# The finite-window law in the ordinary recovery argument

The limit law is sampled on a finite time window. Its signed pushforward
on the requested exterior coordinates is specified by test integrals.
The product of signs is treated internally, using one conditional
expectation at a time and the same sample at every site.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology MeasureTheory PrimeClasses
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
  {s : Finset (𝓞 K)} {W : ℕ → Set (ℤ → ℂ)} {j : 𝓞 K}

structure ExteriorWindow (s : Finset (𝓞 K)) where
  X : Type
  [space : MeasurableSpace X]
  μ : Measure X
  [finite : IsFiniteMeasure μ]
  M : 𝓞 K → MeasurableSpace X
  sign : 𝓞 K → X → ℝ
  F : 𝓞 K → X → ℝ
  w : X → ℂ
  sub : ∀ i ∈ s, M i ≤ space
  bound : ∀ᵐ x ∂μ, ∀ i ∈ s, |sign i x| ≤ 1
  other : ∀ i ∈ s, ∀ t ∈ s, t ≠ i → AEStronglyMeasurable[M i] (sign t) μ
  approx : ∀ i ∈ s, ∀ t ∈ s, t ≠ i → ExteriorProducts.Approx μ (M i) (F t)
  intSign : ∀ i ∈ s, Integrable (sign i) μ
  cond : ∀ i ∈ s, μ[sign i | M i] =ᵐ[μ] F i
  intWeight : Integrable w μ
  visible : ∀ i ∈ s, AEStronglyMeasurable[M i] w μ

namespace ExteriorWindow
variable (Z : ExteriorWindow s) {B : RowFrame e s.card}

def original : ℂ :=
  letI := Z.space
  ∫ x, Z.w x * ∏ i ∈ s, (Z.sign i x : ℂ) ∂Z.μ

def evaluate (g : (↥s → ℝ) → ℂ) : ℂ :=
  letI := Z.space
  ∫ x, Z.w x * g (fun i => Z.F i.val x) ∂Z.μ

/-- One pushforward comparison, for functions of the joint tuple.
All coordinates use the very same prime, residue, shift and sample. -/
def push (D : MixedRows (s := s) B W j) (n : ℕ) (g : (↥s → ℝ) → ℂ) : ℂ :=
  letI := D.meas n
  letI := B.qall n
  ∫ y, (𝔼 z : B.Period n, 𝔼 i : ↥(B.T n), 𝔼 x : ↥(cube e (B.P n)),
    (RowSample.mark B n z i x : ℂ) *
      ((D.row n y).u i.val * g (fun t => (D.row n y).V z i x t.val))) ∂D.μ n

theorem product (D : MixedRows (s := s) B W j) (c : ℂ) (n : ℕ)
    {δ : ℝ} (h : ∀ g : (↥s → ℝ) → ℂ, Continuous g →
      (∀ a : ↥s → ℝ, (∀ i, |a i| ≤ 1) → ‖g a‖ ≤ 1) →
      ‖Z.evaluate g - c * push D n g‖ ≤ δ) :
    ‖Z.original - c * D.moment n‖ ≤ δ := by
  let _ := Z.space
  let _ := Z.finite
  let _ := D.meas n
  let _ := B.qall n
  let g : (↥s → ℝ) → ℂ := fun a => ∏ t : ↥s, (a t : ℂ)
  have hg : Continuous g := by unfold g; fun_prop
  have hp (a : 𝓞 K → ℝ) :
      g (fun t => a t.val) = ∏ t ∈ s, (a t : ℂ) :=
    Finset.prod_attach s (fun t => (a t : ℂ))
  have he := ExteriorProducts.conditional_products_of_approx Z.μ s Z.M
    Z.sign Z.F Z.sub Z.bound Z.other Z.approx Z.intSign Z.cond Z.w Z.intWeight Z.visible
  have hg1 (a : ↥s → ℝ) (ha : ∀ i, |a i| ≤ 1) : ‖g a‖ ≤ 1 := by
    unfold g
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact ha i
  have hu : Z.evaluate g = ∫ x, Z.w x * ∏ t ∈ s, (Z.F t x : ℂ) ∂Z.μ := by
    unfold evaluate
    exact integral_congr_ae (Eventually.of_forall fun x =>
      congrArg (Z.w x * ·) (hp (fun t => Z.F t x)))
  have hpushed : push D n g = D.moment n := by
    unfold push MixedRows.moment
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    unfold RowSample.value
    refine Finset.expect_congr rfl fun z _ => Finset.expect_congr rfl fun i _ =>
      Finset.expect_congr rfl fun x _ => ?_
    rw [hp ((D.row n y).V z i x)]
  have ha := h g hg hg1
  rw [hu, hpushed, ← he] at ha
  exact ha

end ExteriorWindow

/-- Construct a finite time window and its sampled prime rows for each
accuracy. The observation of the unconditioned signs is compared to
the original ordinary averages. No decorrelation is assumed here. -/
def WindowRealization (K : Type) [Field K] [NumberField K]
    (W : ℕ → Set (ℤ → ℂ)) : Prop :=
  ∀ e : Coordinates K, LocalUniformity e →
    ∀ Ω : Set (Fin (Module.finrank ℚ K) → ℝ), Bornology.IsBounded Ω →
    volume (frontier Ω) = 0 → ∀ s : Finset (𝓞 K), s.Nonempty → Even s.card →
    ∀ R : ℕ → ℝ, Tendsto R atTop atTop → ∀ ε : ℝ, 0 < ε →
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∃ Z : ExteriorWindow s,
      (∀ n, ‖(evenAverage e Ω s (R (φ n)) : ℂ) - Z.original‖ ≤ ε) ∧
      ∃ j ∈ s, ∃ B : RowFrame e s.card,
      LogPrimeAsymptotic B.T B.P ∧ KaiVolumeInput K
        (translateWindow (fun R => cube e (B.side R + 1)) B.offset) s.card ∧
      ∃ D : MixedRows (s := s) B W j, ∃ c : ℂ, ∀ n, ∀ g : (↥s → ℝ) → ℂ,
        Continuous g → (∀ a : ↥s → ℝ, (∀ i, |a i| ≤ 1) → ‖g a‖ ≤ 1) →
          ‖Z.evaluate g - c * ExteriorWindow.push D n g‖ ≤ ε

theorem mixtures_of_windows (hw : WindowRealization K W) : MixedRealization K W := by
  intro e hl Ω hΩ hb s hs he R hR ε hε
  obtain ⟨φ,hφ,Z,ha,j,hj,B,hsum,hvol,D,c,h⟩ := hw e hl Ω hΩ hb s hs he R hR (ε / 2) (half_pos hε)
  refine ⟨φ,hφ,j,hj,B,hsum,hvol,D,c,fun n => ?_⟩
  have hp := Z.product D c n (h n)
  have htriangle := norm_add_le ((evenAverage e Ω s (R (φ n)) : ℂ) - Z.original)
    (Z.original - c * D.moment n)
  rw [sub_add_sub_cancel] at htriangle
  exact htriangle.trans ((add_le_add (ha n) hp).trans_eq (add_halves ε))

theorem both_of_separated_and_windows
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hs : Hecke.Hypothesis K → ∀ e : Coordinates K, SparseSeparatedTests e (pulledTests e W))
    (hw : WindowRealization K W) : Theorem12 K ∧ Theorem11 K :=
  both_of_sparse_and_mixtures hi (fun h e => sparse_of_separated (hs h e))
    (mixtures_of_windows hw)

end SarnakK
