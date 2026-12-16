module

public import SarnakK.SignBridgeBoxes
public import SarnakK.SignBridgeUniform
public import SarnakK.HeckeBridgeBudget

/-!
# Simultaneous Gram selection for the two lower levels

The common interval has fixed endpoint ratio. Either shift of the
dyadic exponent can be assigned independently to each of the four
families. No Gram matrix, near-maximizers, or small-angle estimates
are supplied as inputs.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter Topology PrimeTransfer OrdinaryLaw WeightedDescent
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]

def candidateRange (D P : ℕ) : Finset ℕ :=
  Finset.Ico (2 * bandIndex P) (D * (2 * bandIndex P))

set_option maxHeartbeats 2200000 in
theorem BallSupply.four_gram (Q U : BallSupply K) (e : Coordinates K) (k : ℕ)
    {B F τ : ℝ} (hB : 0 < B) (hF : 0 < F) (hτ : 0 < τ) :
    ∃ D : ℕ, 1 < D ∧ ∀ᶠ P : ℕ in atTop, ∀ ℓ ≤ bandIndex P,
    ∀ u : Fin 4 → ℕ, (∀ a, u a = 0 ∨ u a = ℓ) → ∀ Z : GramBoxes e P k,
    ∃ V : ∀ a, AuxiliaryBands ↥(candidateRange D P) (2^Z.m a) (Q.T P),
      (∀ a i, (V a).P i = U.T (2^(i.val - u a))) ∧
      ∀ᶠ X in atTop, ∀ {β : Type} [Fintype β]
        (Y : Z.Placement (Q.T P) X B β) (f : EuclideanSpace ℝ β), ‖f‖^2 ≤ F →
        GramBounds Finset.univ (Y.families V) f τ := by
  obtain ⟨D,N,hD,δ,hδ,hbudget⟩ := U.band_budget hB hF hτ
  refine ⟨D,hD,?_⟩
  filter_upwards [Q.gram_entries U e (D*2) k hB hδ,
    bandIndex_large.eventually (eventually_ge_atTop N)] with P hgram hP ℓ hℓ u hu Z
  let s := candidateRange D P
  let j := fun a i => i - u a
  have hj (a : Fin 4) (i : ℕ) (_ : i ∈ s) : j a i ∈ ({i,i-ℓ} : Finset ℕ) := by
    rcases hu a with h|h <;> simp [j,h]
  obtain ⟨w,M,hw,hV,hm,hb⟩ := hbudget (2*bandIndex P) (D*(2*bandIndex P)) ℓ
    (by omega) le_rfl (by omega) j hj
  have hidx (a : Fin 4) (i : ↥s) :
      bandIndex P ≤ j a i.val ∧ j a i.val ≤ D*2*bandIndex P := by
    have h := Finset.mem_Ico.mp i.property
    rw [mul_assoc D 2]
    unfold j
    have h' := hu a
    omega
  have hinj (a : Fin 4) : Function.Injective (fun i : ↥s => j a i.val) := by
    intro i l h
    have h₁ := (Finset.mem_Ico.mp i.property).1
    have h₂ := (Finset.mem_Ico.mp l.property).1
    have h' := hu a
    apply Subtype.ext
    change i.val - u a = l.val - u a at h
    omega
  let _ := Z.finite
  let _ := Z.nonempty
  have he (a : Fin 4) := hgram (Z.m a) (Z.side a) (fun i : ↥s => j a i.val)
    (hinj a) (hidx a) (fun i => (hV a i.val i.property).2.1)
    (Z.S a) (Z.D a) (Z.net a) (Z.count a) (Z.reg a)
  choose V hv hentries using he
  refine ⟨V,hv,?_⟩
  filter_upwards [eventually_all.mpr hentries] with X hx
  intro β _ Y f hf
  have hv' (a : Fin 4) (i : ↥s) : (V a).V i = realMass (U.bands j a i.val) := by
    exact congrArg realMass (hv a i)
  refine Y.gram V f (fun i => w i.val) hB.le hδ.le hτ.le
    (fun i => hw i.val i.property) ?_ (M := M) ?_ hf hx ?_
  · intro a i
    rw [hv']
    exact (hV a i.val i.property).2.2
  · intro a
    simp only [hv']
    have h := hm a
    rw [← Finset.sum_coe_sort] at h
    exact h
  rw [Finset.sum_coe_sort]
  exact hb

end SarnakK.Hecke
