module

public import SarnakK.LawEntropyRows

/-!
# A dictionary step with no free messages or decoders

Each row transmits the old dictionary word at its pulled-back state.
The old word was fixed before the fresh cells. The new word and its
measurability are constructed here, with explicit cost and error.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped BigOperators Classical

variable {K V J S : Type} [Field K] [NumberField K] [Fintype V] [Nonempty V]
    [Fintype J] [Nonempty J] [Fintype S] [DecidableEq S]
    {I : S → Type} [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    [∀ s, Nontrivial (I s)] (q : Ideal (𝓞 K)) (p : (Σ s, I s) → Ideal (𝓞 K))
    [Fintype (𝓞 K ⧸ q)] [∀ l, Fintype (𝓞 K ⧸ p l)] [∀ l, Nontrivial (𝓞 K ⧸ p l)]
    [Fintype (𝓞 K ⧸ (q ⊓ ⨅ l, p l))] [∀ d, Fintype (𝓞 K ⧸ rowModulus p d)]
    (hc : ∀ l, IsCoprime q (p l)) (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
local notation "T" => (q ⊓ ⨅ l, p l)
local notation "Y" => TimedOrbit K
local notation "cap" => ((2:ℝ) ^ Fintype.card S)⁻¹
variable {e : Coordinates K} {Ω Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {μ ρ : Measure (TimedOrbit K)} [IsFiniteMeasure μ] [IsFiniteMeasure ρ]

def nextCost (θ c : ℝ) : ℝ :=
  Real.log (2 * (Ideal.absNorm q : ℝ)) + (∑ j, Real.log (Ideal.absNorm (p j))) +
    θ * ((∏ s, (Fintype.card (I s) : ℝ)) * c)

def nextError (A : S → ℝ) (H : ℕ) (M θ c : ℝ) : ℝ :=
  let B := ∏ s, slotPenalty (fun s i => 𝓞 K ⧸ p ⟨s,i⟩) A s
  2 * Real.sqrt cap + Real.sqrt (Real.sqrt
    (8 * (((M / H) * (∏ s, A s) * B) * cap * c / θ)))

set_option maxHeartbeats 3500000 in
theorem TimedSamples.advance_dictionary (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop) (hm : 0 < μ.real Set.univ)
    (hρ : TimedSamples e Ψ R (U : Filter ℕ) ρ) (hΨ : Bornology.IsBounded Ψ)
    (hr : 0 < ρ.real Set.univ)
    (hq : q ≠ ⊥) (hn : ∀ l, p l ≠ ⊥) (hT : T ≠ ⊥)
    (a : (∀ s, I s) → 𝓞 K) (v : V → 𝓞 K) (u : J → 𝓞 K)
    (hs : ∀ d, (timeMul e (a d)) ⁻¹' Ω ⊆ Ψ)
    (C : ∀ d, RowCover (rowModulus p d) (a d) v u) (hv : Function.Injective v)
    (hd : ∀ (d : ∀ s, I s) (t : S) (i : I t), d t ≠ i → ∀ x y,
      Ideal.absNorm (Ideal.span {v x - v y}) <
        (∏ s, Ideal.absNorm (p ⟨s,d s⟩)) * Ideal.absNorm (p ⟨t,i⟩))
    (W : (𝓞 K ⧸ q) → ℝ) {M : ℝ} (hM : 0 ≤ M) (hw : ∀ b, 0 ≤ W b)
    (hW : ∀ b, W b ≤ M) (ht : (𝔼 b, W b) ≤ 1)
    (hu : ∀ t, IsUnit t → ∀ b, W (t * b) = W b)
    (A : S → ℝ) (hA : ∀ s i, (Ideal.absNorm (p ⟨s,i⟩) : ℝ) ≤ A s)
    {η θ c : ℝ} (hsize : ∀ d, (μ.real Set.univ)⁻¹ *
      ((Ideal.absNorm (rowModulus p d) : ℝ)^2 * Fintype.card J / Fintype.card V) ≤
      η * (ρ.real Set.univ)⁻¹) (hθ : 0 < θ)
    (D : Finset (J → ℝ)) (hD : D.Nonempty) (hc' : Real.log (2 * (D.card : ℝ)) ≤ c)
    (hB : ∀ w ∈ D, ∀ i, |w i| ≤ 1) (g : Y → J → ℝ) (hg : Measurable g)
    (hmem : ∀ y, g y ∈ D) :
    ∃ E : Finset (V → ℝ), E.Nonempty ∧ Real.log (2 * (E.card : ℝ)) ≤ nextCost q p θ c ∧
      (∀ w ∈ E, ∀ x, |w x| ≤ 1) ∧
      ∃ f : Y → V → ℝ, Measurable f ∧ (∀ y, f y ∈ E) ∧
        Real.sqrt (wordError e μ T hT (combinedWeight q p hc hp W) v f) ≤
          Real.sqrt (η * penaltyError q p e ρ hq hn W u g) +
            nextError p A (Fintype.card V) M θ c := by
  let _ : Nonempty (↥D) := hD.to_subtype
  let m (d : ∀ s, I s) := messageState e (C d).nonzero (C d).ne (C d).rep
  let msg (y : Y) (d : ∀ s, I s) : ↥D := ⟨g (m d y),hmem _⟩
  have ha (d : ∀ s, I s) (w : ↥D) : MeasurableSet {y | msg y d = w} := by
    have he : {y | msg y d = w} = (g ∘ m d) ⁻¹' {w.val} := by
      ext y
      exact Subtype.ext_iff
    rw [he]
    exact hg.comp (measurable_messageState e (C d).nonzero (C d).ne (C d).rep)
      (measurableSet_singleton _)
  let read (d : ∀ s, I s) (_ : PublicCells q p) (x : V) (w : ↥D) :=
    weight .liouville (a d) * w.val ((C d).index x)
  have hf (d b x w) : |read d b x w| ≤ 1 := by
    unfold read
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_weight_le_one .liouville _)).trans
      (hB _ w.property _)
  have hlog : Real.log (Fintype.card (↥D)) ≤ c := by
    rw [Fintype.card_coe]
    exact (Real.log_le_log (by exact_mod_cast Finset.card_pos.mpr hD)
      (by linarith [Nat.cast_nonneg (α := ℝ) D.card] :
        (D.card : ℝ) ≤ 2 * (D.card : ℝ))).trans hc'
  have hcost : 0 ≤ c := (Real.log_nonneg (by exact_mod_cast
    (show 1 ≤ Fintype.card (↥D) from Fintype.card_pos))).trans hlog
  obtain ⟨E,hE,hcE,hbE,f,hf',hmE,herr⟩ := h.entropy_period q p hc hp
    (h.stationary hΩ hb hR) hm hq hn hT v hv hd W hM hw hW ht A hA
    msg ha hcost hlog hθ read hf
  have hrow := h.transport_batch q p hc hp hΩ hb hR hm hρ hΨ hr hq hn hT hs C hv W hw hu
    g hg (fun y => hB _ (hmem y)) hsize
  refine ⟨E,hE,hcE,hbE,f,hf',hmE,?_⟩
  rw [add_assoc] at herr
  exact herr.trans (add_le_add (Real.sqrt_le_sqrt hrow) le_rfl)

end SarnakK.OrdinaryLaw
