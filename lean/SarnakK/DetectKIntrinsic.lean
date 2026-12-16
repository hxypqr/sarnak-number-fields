module

public import SarnakK.DetectKAxis

/-!
# A quotient formulation of the remaining central factorization input

The hypotheses explicitly use the nilpotency class, the bracket
filtration, the rational line and its intrinsic frequency bound.
Both input and output paths use iterated group differences.

This does not assume or prove the cited result. Identifying the chart
with a controlled adapted Mal'cev system is still a separate question.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Hecke Lifting Interpolation PolynomialSpace AddCircle
open scoped Classical BigOperators commutatorElement

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M N r L : ℕ}

namespace PolynomialSpace

structure FilteredGroup {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M) : Prop where
  classBound : (⊤ : Subgroup X.G).lowerCentralSeries s = ⊥
  first : A.layer 0 = ⊤
  second : A.layer 1 = ⊤
  decreasing : Antitone A.layer
  stop : A.layer (s+1) = ⊥
  bracket : ∀ r t, ⁅A.layer r,A.layer t⁆ ≤ A.layer (r+t)
  central : A.axisGroup ≤ Subgroup.center X.G
  axis : Set.range (fun x : ↥A.axisGroup => X.lieCoord s x.val) =
    (Submodule.span ℝ ({Pi.single A.j (1:ℝ)} : Set (X.I → ℝ)) : Set (X.I → ℝ))
  period : ∀ t, A.Z.z t ∈ X.lattice ↔ ∃ n : ℤ, t = n

theorem CentralData.filtered (A : X.CentralData s M) (hg : X.ExactGrid) : FilteredGroup A :=
  ⟨A.lower_central_stop,A.layer_zero,A.layer_one,A.descending,A.layer_stop,A.bracket,
    A.axis_central,A.log_axis_range,A.orbit_period hg⟩

structure IntrinsicSignal {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M)
    (L N : ℕ) (g : 𝓞 K → X.G) (F : X.G ⧸ X.lattice → ℂ) (m : ℤ) : Prop where
  polynomial : A.GroupPolynomial g
  initial : g 0 = 1
  nonzero : m ≠ 0
  frequency : A.VerticalHeight m N
  unit : ∀ x, ‖F x‖ ≤ 1
  character : ∀ (t : ℝ) (x : X.G),
    F (A.Z.z t*x) = fourier m (t : AddCircle (1:ℝ)) * F x
  lip : ∀ x y, ‖F x - F y‖ ≤ N * X.cosetLength x y
  mean : (N:ℝ)⁻¹ ≤ ‖cubeMean e L (fun x : X.G => F x) g‖

theorem QuotientSignal.intrinsic {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {F : X.G ⧸ X.lattice → ℂ} {m : ℤ}
    (h : QuotientSignal A L g F m) (hg : X.ExactGrid) (hr : Fintype.card X.I ≤ r)
    (hn : M * conjugateCost r s M ≤ N) : IntrinsicSignal A L N g F m := by
  have hm := (Nat.le_mul_of_pos_right _ (conjugateCost_pos r s M)).trans hn
  have hM : (0:ℤ) < M := (abs_pos.mpr h.nonzero).trans_le h.height
  have hp : (0:ℝ) < M := by exact_mod_cast hM
  have hd (x y : X.G ⧸ X.lattice) : 0 ≤ X.cosetLength x y :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (h.lip x y)) hp
  refine ⟨A.polynomial h.path,h.initial,h.nonzero,?_,h.unit,h.character,?_,?_⟩
  · exact fun t u => (A.vertical hg hr h.height t u).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (hd _ _))
  · exact fun x y => (h.lip x y).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (hd _ _))
  exact (inv_anti₀ hp (Nat.cast_le.mpr hm)).trans h.mean

def intrinsicFactors {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M)
    (L B : ℕ) (g : 𝓞 K → X.G) : Prop :=
  ∃ H : Subgroup X.G, H ⊓ A.axisGroup = ⊥ ∧
    PlaneHeight B (Set.range fun x : ↥H => X.lieCoord s x.val) ∧
    ∃ ε f γ, A.GroupPolynomial ε ∧ A.GroupPolynomial f ∧ A.GroupPolynomial γ ∧
      ε 0 = 1 ∧ f 0 = 1 ∧ γ 0 = 1 ∧ X.chainSteps L B ε ∧
      PositiveRational e X.coord B γ ∧ (∀ t, f t ∈ H) ∧
      ∀ t, g t = ε t * f t * γ t

theorem intrinsicFactors.metric {A : X.CentralData s M} {g : 𝓞 K → X.G}
    (h : intrinsicFactors A L N g) : metricFactors A L N g := by
  obtain ⟨H,hz,hp,ε,f,γ,hε,hf,hγ,hh⟩ := h
  exact ⟨H,A.axis_trivial hz,hp,ε,(A.group_polynomial_iff _).mp hε,
    f,(A.group_polynomial_iff _).mp hf,γ,(A.group_polynomial_iff _).mp hγ,hh⟩

end PolynomialSpace

def IntrinsicCentralEstimate (e : Coordinates K) (s : ℕ) : Prop :=
  ∃ D : ℕ → ℕ, (∀ u : ℕ → ℕ, TowerBound u → TowerBound (fun n => D (u n))) ∧
    (∀ r, 0 < D r) ∧ ∀ r M N L, 11 ≤ M → M ≤ N → N^(D r) ≤ L →
    ∀ {X : PolynomialSpace e} (A : X.CentralData s M), X.ExactGrid → Fintype.card X.I ≤ r →
    FilteredGroup A → ∀ g F m, IntrinsicSignal A L N g F m → intrinsicFactors A L (N^(D r)) g

theorem IntrinsicCentralEstimate.metric (h : IntrinsicCentralEstimate e s) :
    MetricCentralEstimate e s := by
  obtain ⟨D,hD,hd,h⟩ := h
  refine ⟨fun r => (1 + metricExponent s r) * D r,
    fun u hu => ((TowerBound.const 1).add (metricExponent_tower hu)).mul (hD u hu),
    fun r => Nat.mul_pos (by omega) (hd r),?_⟩
  intro r M L hm hl X A hg hr g F m he
  let N := M^(1+metricExponent s r)
  have hn : M * conjugateCost r s M ≤ N := by
    unfold N
    rw [pow_add,pow_one]
    exact Nat.mul_le_mul_left _ (metric_cost_le_power (by omega))
  have hM := (Nat.le_mul_of_pos_right _ (conjugateCost_pos r s M)).trans hn
  rw [pow_mul] at hl ⊢
  exact (h r M N L hm hM hl A hg hr (A.filtered hg) g F m (he.intrinsic hg hr hn)).metric

theorem IntrinsicCentralEstimate.graphs (h : IntrinsicCentralEstimate e s) :
    Lifting.Bundle.Flag.GraphDetection e s :=
  h.metric.graphs

end SarnakK.PrimeTransfer.MarkWave
