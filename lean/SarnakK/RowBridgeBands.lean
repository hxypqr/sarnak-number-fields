module

public import SarnakK.LawEntropyRecovery

/-!
# Public, suffix and top residues are jointly uniform under the normalized sample law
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
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]
variable {I T : Type} {q : Ideal (𝓞 K)} {p : I → Ideal (𝓞 K)} {P : T → Ideal (𝓞 K)}
    (hn : ∀ i, p i ≠ ⊥) (hN : ∀ i, P i ≠ ⊥)

include hn hN in
omit [NumberField K] in
theorem jointNe : ∀ i, Sum.elim p P i ≠ ⊥ := Sum.rec hn hN

omit [NumberField K] in
theorem jointCoprime (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (hP : Pairwise (fun i j => IsCoprime (P i) (P j)))
    (hc : ∀ i j, IsCoprime (p i) (P j)) :
    Pairwise (fun i j => IsCoprime (Sum.elim p P i) (Sum.elim p P j)) := by
  rintro (i|i) (j|j) hij
  · exact hp (fun h => hij (congrArg Sum.inl h))
  · exact hc i j
  · exact (hc j i).symm
  · exact hP (fun h => hij (congrArg Sum.inr h))

variable [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    [Fintype (𝓞 K ⧸ q)] [∀ i, Fintype (𝓞 K ⧸ p i)] [∀ i, Fintype (𝓞 K ⧸ P i)]

set_option maxHeartbeats 1200000 in
theorem TimedSamples.unit_bands (h : TimedSamples e Ω R l μ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ) (hμ : 0 < μ.real Set.univ)
    (hq : q ≠ ⊥) (hq₁ : ∀ i, IsCoprime q (p i)) (hq₂ : ∀ i, IsCoprime q (P i))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (hP : Pairwise (fun i j => IsCoprime (P i) (P j))) (hc : ∀ i j, IsCoprime (p i) (P j))
    (g : (𝓞 K ⧸ q) → (∀ i, 𝓞 K ⧸ p i) → (∀ i, 𝓞 K ⧸ P i) → ℝ) :
    Integrable (fun y : Y => g (readIdeal e q hq y.2) (readRows e p hn y)
      (readRows e P hN y)) (unitMass μ) ∧
    (∫ y, g (readIdeal e q hq y.2) (readRows e p hn y) (readRows e P hN y) ∂unitMass μ) =
      𝔼 b, 𝔼 x, 𝔼 z, g b x z := by
  let _ : ∀ i, Fintype (𝓞 K ⧸ Sum.elim p P i) :=
    Sum.rec (fun i => inferInstanceAs (Fintype (𝓞 K ⧸ p i)))
      (fun i => inferInstanceAs (Fintype (𝓞 K ⧸ P i)))
  let F (b : 𝓞 K ⧸ q) (z : ∀ i, 𝓞 K ⧸ Sum.elim p P i) :=
    g b (fun i => z (.inl i)) (fun i => z (.inr i))
  have hqc : ∀ i, IsCoprime q (Sum.elim p P i) := Sum.rec hq₁ hq₂
  have H := h.unit_crt hs hμ hq (jointNe hn hN) hqc (jointCoprime hp hP hc) F
  refine ⟨H.1,H.2.trans ?_⟩
  refine Finset.expect_congr rfl fun b _ => ?_
  let E := Equiv.sumPiEquivProdPi (fun i => 𝓞 K ⧸ Sum.elim p P i)
  have he := Fintype.expect_equiv E (F b) (fun x => g b x.1 x.2) (fun _ => rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product] at he
  exact he

end SarnakK.OrdinaryLaw
