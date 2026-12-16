module

public import SarnakK.RowBridgePartition
public import SarnakK.RowBridgeCompare
public import SarnakK.FiniteMixture
public import SarnakK.SeedIntegrable

/-!
# Measurable choices of finite records and integrable fitting losses
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K

theorem measurableSet_readRows {I : Type} [Fintype I] (e : Coordinates K)
    (p : I → Ideal (𝓞 K)) (hn : ∀ i, p i ≠ ⊥) (z : ∀ i, 𝓞 K ⧸ p i) :
    MeasurableSet {y : Y | readRows e p hn y = z} := by
  have he : {y : Y | readRows e p hn y = z} =
      ⋂ i, {y : Y | readIdeal e (p i) (hn i) y.2 = z i} := by
    ext y
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,funext_iff,readRows]
  rw [he]
  exact MeasurableSet.iInter fun i => measurableSet_timed_residue e (hn i) (z i)

variable {X B J : Type} [MeasurableSpace X] {μ : Measure X}

theorem record_atoms {b : X → B} {j : X → J}
    (hb : ∀ a, MeasurableSet {y | b y = a}) (hj : ∀ k, MeasurableSet {y | j y = k})
    (a : B × J) : MeasurableSet {y | (b y,j y) = a} := by
  rcases a with ⟨x,k⟩
  simpa only [Prod.mk.injEq,Set.ofPred_and] using (hb x).inter (hj k)

theorem record_integrable [Fintype B] {b : X → B} (hb : ∀ a, MeasurableSet {y | b y = a})
    (g : B → X → ℝ) (hg : ∀ a, Integrable (g a) μ) :
    Integrable (fun y => g (b y) y) μ := by
  let h (a : B) := Set.indicator {y : X | b y = a} (g a)
  have hi (a : B) : Integrable (h a) μ := (hg a).indicator (hb a)
  refine (integrable_finsetSum Finset.univ fun a _ => hi a).congr ?_
  filter_upwards with y
  simp [h,Set.indicator]

variable {V I : Type} [Fintype V] [Fintype I] [IsFiniteMeasure μ]

theorem fitBill_integrable (W : V → ℝ) (k F : V → I → ℝ) (target : X → V → ℝ)
    (hi : ∀ x, Integrable (fun y => target y x) μ)
    (hs : ∀ x, Integrable (fun y => (target y x)^2) μ) :
    Integrable (fun y => fitBill W k F (target y)) μ := by
  have hf (x : V) (i : I) : Integrable (fun y => (F x i - target y x)^2) μ :=
    (Sampling.integrable_residual (hi x) (hs x) (F x i)).congr
      (Eventually.of_forall fun y => by dsimp only; ring)
  unfold fitBill sites doubleFit fit
  refine Integrable.add (Integrable.const_mul ?_ _) (Integrable.const_mul ?_ _)
  · exact integrable_rows _ fun x => Integrable.const_mul (integrable_rows _
      fun i => (hf x i).const_mul _) _
  · exact integrable_rows _ fun x => Integrable.const_mul (integrable_rows _
      fun i => (hf x i).const_mul _) _

end SarnakK.OrdinaryLaw
