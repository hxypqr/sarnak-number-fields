module

public import SarnakK.LawEntropyMarginal
public import SarnakK.LawEntropyGeometry
public import SarnakK.RowBridgeJoint
public import SarnakK.FiniteMixture

/-!
# Public atoms and the new total mass in a timed sample

The public data are the old residue and all the fresh label residues.
The sampled CRT identity yields independence of the two parts. This is
used before choosing any message and requires no assumption about signs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open MeasureTheory Filter NumberField CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K

theorem ideal_atom_measurable (e : Coordinates K) (q : Ideal (𝓞 K)) (hq : q ≠ ⊥)
    (b : 𝓞 K ⧸ q) : MeasurableSet {y : Y | readIdeal e q hq y.2 = b} := by
  let _ := timed_borel K
  let f (z : 𝓞 K ⧸ q) : ℝ := if z = b then 1 else 0
  have hm : Measurable (fun y : Y => f (readIdeal e q hq y.2)) :=
    ((continuous_readIdeal e q hq f).comp continuous_snd).measurable
  have he : {y : Y | readIdeal e q hq y.2 = b} =
      (fun y : Y => f (readIdeal e q hq y.2)) ⁻¹' {(1:ℝ)} := by
    ext y
    simp [f]
  rw [he]
  exact hm (measurableSet_singleton _)

variable {S : Type} {I : S → Type}
    (q : Ideal (𝓞 K)) (p : (Σ s, I s) → Ideal (𝓞 K))

abbrev PublicCells := (𝓞 K ⧸ q) × (∀ l, 𝓞 K ⧸ p l)

def cellRecord (e : Coordinates K) (hq : q ≠ ⊥) (hn : ∀ l, p l ≠ ⊥) (y : Y) :
    PublicCells q p := (readIdeal e q hq y.2, readRows e p hn y)

theorem cellRecord_measurable [Fintype S] [∀ s, Fintype (I s)]
    (e : Coordinates K) (hq : q ≠ ⊥) (hn : ∀ l, p l ≠ ⊥) (b : PublicCells q p) :
    MeasurableSet {y : Y | cellRecord q p e hq hn y = b} := by
  have he : {y : Y | cellRecord q p e hq hn y = b} =
      {y : Y | readIdeal e q hq y.2 = b.1} ∩
        ⋂ l, {y : Y | readIdeal e (p l) (hn l) y.2 = b.2 l} := by
    ext y
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,cellRecord,Prod.ext_iff,
      funext_iff,readRows]
  rw [he]
  exact (ideal_atom_measurable e q hq _).inter
    (MeasurableSet.iInter fun _ => ideal_atom_measurable e _ _ _)

def cellLabels (b : PublicCells q p) (s : S) (i : I s) : 𝓞 K ⧸ p ⟨s,i⟩ := b.2 ⟨s,i⟩

variable [Fintype S] [DecidableEq S] [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    [∀ s, Nontrivial (I s)] [Fintype (𝓞 K ⧸ q)]
    [∀ l, Fintype (𝓞 K ⧸ p l)] [∀ l, Nontrivial (𝓞 K ⧸ p l)]
    {V : Type} [Fintype V] {e : Coordinates K}
    {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {R : ℕ → ℝ}
    {l : Filter ℕ} [l.NeBot] {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]

set_option maxHeartbeats 1200000 in
theorem TimedSamples.stage_mass (h : TimedSamples e Ω R l μ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ) (hμ : 0 < μ.real Set.univ)
    (hq : q ≠ ⊥) (hn : ∀ j, p j ≠ ⊥) (hc : ∀ j, IsCoprime q (p j))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (a : ∀ s i, 𝓞 K ⧸ p ⟨s,i⟩) (v : V → 𝓞 K) (W : (𝓞 K ⧸ q) → V → ℝ) :
    let u := cellRecord q p e hq hn
    let z := stageResidues p (cellLabels q p) v
    (∫ y, ∑ x, W (u y).1 x * ∏ s, L (a s) (z (u y) x s) ∂unitMass μ) =
      𝔼 b, ∑ x, W b x := by
  intro u z
  let shift (x : V) (s : S) (i : I s) : 𝓞 K ⧸ p ⟨s,i⟩ := Ideal.Quotient.mk _ (v x)
  let g (b : 𝓞 K ⧸ q) (r : ∀ j, 𝓞 K ⧸ p j) :=
    ∑ x, W b x * ∏ s, L (a s) (fun i => r ⟨s,i⟩ + shift x s i)
  have he := (h.public_crt hs hq hn hc hp g).2
  change (∫ y, g (readIdeal e q hq y.2) (readRows e p hn y) ∂unitMass μ) = _
  rw [unitMass_integral,he,← mul_assoc,inv_mul_cancel₀ hμ.ne',one_mul]
  exact public_stage_mean (Q := fun j => 𝓞 K ⧸ p j) a shift W

end SarnakK.OrdinaryLaw
