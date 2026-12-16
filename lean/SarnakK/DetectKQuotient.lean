module

public import SarnakK.DetectKMetric

/-!
# Descend the observable and recover coordinate increments

The Lipschitz bound for the observable passes through both infima
with the same constant. A metric step gives a coordinate step as
soon as the side length exceeds the comparison cost times the budget.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Lifting Interpolation AddCircle OrdinaryLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M N r L B : ℕ}
    {A : X.CentralData s M} {g : 𝓞 K → X.G} {m : ℤ}

structure QuotientSignal {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M)
    (L : ℕ) (g : 𝓞 K → X.G) (F : X.G ⧸ X.lattice → ℂ) (m : ℤ) : Prop where
  path : g ∈ X.paths
  initial : g 0 = 1
  nonzero : m ≠ 0
  height : |m| ≤ (M:ℤ)
  unit : ∀ x, ‖F x‖ ≤ 1
  character : ∀ (t : ℝ) (x : X.G),
    F (A.Z.z t*x) = fourier m (t : AddCircle (1:ℝ)) * F x
  lip : ∀ x y, ‖F x - F y‖ ≤ M * X.cosetLength x y
  mean : (M:ℝ)⁻¹ ≤ ‖cubeMean e L (fun x : X.G => F x) g‖

theorem CentralSignal.quotient {ψ : X.G → ℂ} (h : CentralSignal A L g ψ m) :
    ∃ F : X.G ⧸ X.lattice → ℂ, QuotientSignal A L g F m := by
  let F (x : X.G ⧸ X.lattice) := ψ x.out
  have he (x : X.G) : F x = ψ x := by
    have hh : x⁻¹ * (x : X.G ⧸ X.lattice).out ∈ X.lattice :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' (x : X.G ⧸ X.lattice)).symm
    simpa only [mul_inv_cancel_left] using h.lattice x _ hh
  have hM : (0:ℤ) < M := (abs_pos.mpr h.nonzero).trans_le h.height
  refine ⟨F,h.path,h.initial,h.nonzero,h.height,fun _ => h.unit _,?_,?_,?_⟩
  · intro t x
    rw [he,he,h.character]
  · intro x y
    rw [← dist_eq_norm]
    refine coset_lip (by exact_mod_cast hM) ?_ x y
    intro a b
    rw [dist_eq_norm,he,he]
    exact h.lip a b
  simpa only [he] using h.mean

def chainSteps (X : PolynomialSpace e) (L B : ℕ) (ε : 𝓞 K → X.G) : Prop :=
  ∀ t, PositiveBox e L t → ∀ j, X.length (ε t) (ε (t+timeBasis e j)) ≤ (B:ℝ)/L

theorem Chain.symm {x y : X.G} {c : ℝ} (h : X.Chain x y c) : X.Chain y x c := by
  induction h with
  | single x y =>
    rw [edge,min_comm]
    exact Chain.single y x
  | join _ _ hi hj =>
    rw [add_comm]
    exact hj.join hi

theorem length_symm (X : PolynomialSpace e) (x y : X.G) : X.length x y = X.length y x := by
  unfold length
  congr 1
  exact Set.ext fun _ => ⟨Chain.symm,Chain.symm⟩

theorem chainSteps.smooth {ε : 𝓞 K → X.G} (h : X.chainSteps L N ε)
    (A : X.CentralData s M) (hr : Fintype.card X.I ≤ r)
    (hl : conjugateCost r s M * N < L) (hb : conjugateCost r s M * N ≤ B) :
    X.smoothSteps L B ε := by
  intro t ht j _
  have h₀ := h t ht j
  rw [length_symm] at h₀
  have h₁ := (coord_le_length A hr _ _).trans
    (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg _))
  rw [← mul_div_assoc,← Nat.cast_mul] at h₁
  have h₂ : ((conjugateCost r s M * N:ℕ):ℝ)/L < 1 := by
    exact (div_lt_one (by exact_mod_cast Nat.zero_lt_of_lt hl : (0:ℝ) < L)).mpr
      (by exact_mod_cast hl)
  refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (Nat.cast_nonneg _))
  exact le_of_not_gt fun hh => (not_le_of_gt (lt_min h₂ hh)) h₁

def metricFactors {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M)
    (L B : ℕ) (g : 𝓞 K → X.G) : Prop :=
  ∃ H : Subgroup X.G, (∀ t, A.Z.z t ∈ H → t = 0) ∧
    PlaneHeight B (Set.range fun x : ↥H => X.lieCoord s x.val) ∧
    ∃ ε ∈ X.paths, ∃ f ∈ X.paths, ∃ γ ∈ X.paths,
      ε 0 = 1 ∧ f 0 = 1 ∧ γ 0 = 1 ∧ X.chainSteps L B ε ∧
      PositiveRational e X.coord B γ ∧ (∀ t, f t ∈ H) ∧
      ∀ t, g t = ε t * f t * γ t

theorem metricFactors.coordinates (h : metricFactors A L N g) (hr : Fintype.card X.I ≤ r)
    (hl : conjugateCost r s M * N < L) (hb : conjugateCost r s M * N ≤ B) :
    factors A L B g := by
  obtain ⟨H,hz,hp,ε,hε,f,hf,γ,hγ,h₀,h₁,h₂,hs,⟨q,hq,hq',hv⟩,hh,he⟩ := h
  have hN : N ≤ B := (Nat.le_mul_of_pos_left _ (conjugateCost_pos r s M)).trans hb
  exact ⟨H,hz,hp.mono hN,ε,hε,f,hf,γ,hγ,h₀,h₁,h₂,hs.smooth A hr hl hb,
    ⟨q,hq,hq'.trans hN,hv⟩,hh,he⟩

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
