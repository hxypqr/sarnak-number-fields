module

public import SarnakK.DetectKSignal

/-!
# Transport of all three factors

The rational subgroup is measured in the first-kind chart, the
smooth path in the second-kind metric and the rational path in the
second-kind grid. All three costs are powers of the same parameter.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M N r L b : ℕ}

def adaptedFactors {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M)
    (hg : X.ExactGrid) (L B : ℕ) (g : 𝓞 K → X.G) : Prop :=
  ∃ H : Subgroup X.G, H ⊓ A.axisGroup = ⊥ ∧
    PlaneHeight B (Set.range fun x : ↥H => A.firstKind x.val) ∧
    ∃ ε f γ, A.GroupPolynomial ε ∧ A.GroupPolynomial f ∧ A.GroupPolynomial γ ∧
      ε 0 = 1 ∧ f 0 = 1 ∧ γ 0 = 1 ∧
      (∀ t, PositiveBox e L t → ∀ j,
        (A.secondGauge hg).δ (ε t) (ε (t + timeBasis e j)) ≤ (B:ℝ)/L) ∧
      PositiveRational e (A.chart hg).symm B γ ∧ (∀ t, f t ∈ H) ∧
      ∀ t, g t = ε t * f t * γ t

def factorPrice (s r b : ℕ) :=
  planePrice s r b + (chartPrice s r + b) + (b+s.factorial)*s

theorem factorPrice_tower {u v : ℕ → ℕ} (hu : TowerBound u) (hv : TowerBound v) :
    TowerBound (fun n => factorPrice s (u n) (v n)) :=
  ((planePrice_tower hu hv).add ((chartPrice_tower hu).add hv)).add
    ((hv.add (TowerBound.const s.factorial)).mul (TowerBound.const s))

theorem factorPrice_self : b ≤ factorPrice s r b := by unfold factorPrice; omega

theorem adaptedFactors.intrinsic {A : X.CentralData s M}
    {hg : X.ExactGrid} {g : 𝓞 K → X.G}
    (h : adaptedFactors A hg L (N^b) g) (hr : Fintype.card X.I ≤ r)
    (hm : 2 ≤ M) (hn : M ≤ N) :
    intrinsicFactors A L (N^factorPrice s r b) g := by
  obtain ⟨H,hz,hp,ε,f,γ,hε,hf,hγ,h₁,h₂,h₃,he,hq,hh,hg'⟩ := h
  have hN : 0 < N := by omega
  refine ⟨H,hz,(A.first_plane hg hr hm hn hp).mono
      (Nat.pow_le_pow_right hN (by unfold factorPrice; omega)),
    ε,f,γ,hε,hf,hγ,h₁,h₂,h₃,?_,?_,hh,hg'⟩
  · intro t ht j
    refine (A.compare hg hr hm _ _).trans
      ((mul_le_mul_of_nonneg_left (he t ht j) (by positivity)).trans ?_)
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have ha : M^chartPrice s r * N^b ≤ N^factorPrice s r b := by
      refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _)).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right hN (by unfold factorPrice; omega)
    exact_mod_cast ha
  obtain ⟨q,hq₁,hq₂,hq₃⟩ := A.rational_transfer hg hq
  refine ⟨q,hq₁,hq₂.trans ?_,hq₃⟩
  rw [Interpolation.gridCost,one_mul]
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (exp_dom (hm.trans hn) _)) _).trans ?_
  rw [← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right hN (by unfold factorPrice; omega)

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
