module

public import SarnakK.PrefixBridgeData
public import SarnakK.PrefixBridgeWords

/-!
# Selecting the upper word, including its actual alphabet cost

A row fit on a cube chooses one offset. Both the residue and the
selected record enter the finite alphabet. This same word controls
the positively marked error against the prediction on the upper law.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory PrimeTransfer RecordFit
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]
    {ν : Measure (TimedOrbit K)} [IsFiniteMeasure ν]
    {J : Type} {q c r : Ideal (𝓞 K)} {T : Finset (𝓞 K)} {H : ℕ}

def PrefixAligned.cost (B : PrefixAligned e) : ℝ :=
  letI := B.finite
  Real.log (Fintype.card B.J)

set_option maxHeartbeats 1800000 in
theorem TimedSamples.choose_prefix_word [Fintype J] [Nonempty J] [Nonempty ↥T]
    [Fintype (𝓞 K ⧸ q)] [∀ i, Fintype (𝓞 K ⧸ principalRow T i)]
    (hν : TimedSamples e Ω R l ν) (hshift : ∀ i, MeasurePreserving (timedShift e i) ν ν)
    (hq : q ≠ ⊥) (hn : ∀ i, principalRow T i ≠ ⊥)
    (hcop : ∀ i, IsCoprime q (principalRow T i))
    (hpair : Pairwise (fun i j => IsCoprime (principalRow T i) (principalRow T j)))
    (hH : 0 < H) (hle : q ≤ Ideal.span {(H : 𝓞 K)})
    (hc : c ≠ ⊥) (hr : r ≠ ⊥) (hqc : q ≤ c) (hqr : q ≤ r)
    (W : (𝓞 K ⧸ c) → ℝ) (L : (𝓞 K ⧸ r) → ℝ)
    (hw : ∀ z, 0 ≤ W z) (hl : ∀ z, 0 ≤ L z)
    {δ ε : ℝ} (D : PrefixFitData e ν T (Subtype.val : ↥(cube e H) → 𝓞 K)
      (prefixUpperWeight hqc hqr W L) hq hn J δ ε) :
    ∃ B : PrefixAligned e, B.H = H ∧
      B.cost = Real.log (Ideal.absNorm q) + Real.log (Fintype.card J) ∧
      (∫ y, markedError e T
        (fun z => W (readIdeal e c hc z.2) * L (readIdeal e r hr z.2))
        B.word (prediction ν 0) y ∂ν) ≤ ν.real Set.univ * (δ + ε) := by
  obtain ⟨a,ha⟩ := hν.prefix_fit_top hshift hq hn hcop hpair (aligned_modulus_ne K hH) hle
    Subtype.val (cube_transversal e hH) (fun _ => rfl) hc hr hqc hqr W L hw hl
    D.A D.envelope D.pick D.F D.integrable D.price D.hit D.meas D.bound
  refine ⟨PrefixAligned.ofPublic hH a hq D.A D.pick D.bound D.meas,rfl,?_,ha⟩
  exact prefixFitWord_cost q J

end SarnakK.OrdinaryLaw
