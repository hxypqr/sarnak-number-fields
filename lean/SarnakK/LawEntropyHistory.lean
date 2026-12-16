module

public import SarnakK.LawEntropyLayer

/-!
# Refining a distribution of earlier dictionaries

Each earlier history can have a different window, period, weight,
dictionary and family of new cells. Its old selector is used for every
new choice over that history. Multiplying the probabilities gives the
law of all extended histories.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K]

structure EntropyHistory (e : Coordinates K) (R : ℕ → ℝ) (U : Ultrafilter ℕ) where
  Index : Type
  [finite : Fintype Index]
  state : Index → EntropyState e R U
  prob : Index → ℝ
  mass : ∑ i, prob i = 1
  nonneg : ∀ i, 0 ≤ prob i

attribute [instance] EntropyHistory.finite

variable {e : Coordinates K} {R : ℕ → ℝ} {U : Ultrafilter ℕ}

def EntropyHistory.start (A : EntropyState e R U) : EntropyHistory e R U where
  Index := Unit
  state _ := A
  prob _ := 1
  mass := by simp
  nonneg _ := zero_le_one

variable (H : EntropyHistory e R U)

abbrev EntropyHistory.Words := ∀ i, EntropyWord (H.state i)
abbrev EntropyHistory.Layers := ∀ i, EntropyLayer (H.state i)

def EntropyHistory.rms (w : H.Words) : ℝ :=
  Real.sqrt (∑ i, H.prob i * (w i).error)

def EntropyHistory.Fits (b : ℝ) : Prop := ∃ w : H.Words, H.rms w ≤ b

theorem EntropyHistory.start_fits {A : EntropyState e R U} (w : EntropyWord A)
    {E : ℝ} (he : w.error ≤ E) : (start A).Fits (Real.sqrt E) := by
  refine ⟨fun _ => w,?_⟩
  change Real.sqrt (∑ _ : Unit, (1:ℝ) * w.error) ≤ _
  rw [Fintype.sum_unique,one_mul]
  exact Real.sqrt_le_sqrt he

theorem EntropyHistory.Fits.mono {H : EntropyHistory e R U} {b b' : ℝ}
    (h : H.Fits b) (hb : b ≤ b') : H.Fits b' := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w,hw.trans hb⟩

def EntropyHistory.expand (B : H.Layers) : EntropyHistory e R U where
  Index := Σ i, (B i).Child
  state x := (B x.1).child x.2
  prob := childWeight H.prob (fun i => (B i).prob)
  mass := (childWeight_law H.prob (fun i => (B i).prob) H.nonneg H.mass
    (fun i => (B i).law.2) (fun i => (B i).law.1)).1
  nonneg := (childWeight_law H.prob (fun i => (B i).prob) H.nonneg H.mass
    (fun i => (B i).law.2) (fun i => (B i).law.1)).2

set_option maxHeartbeats 1500000 in
theorem EntropyHistory.extend (B : H.Layers) (hR : Tendsto R (U : Filter ℕ) atTop)
    {L δ : ℝ} (hl : 0 ≤ L) (hd : 0 ≤ δ)
    (hL : ∀ i, (B i).factor ≤ L) (hδ : ∀ i, (B i).surcharge ≤ δ) (w : H.Words) :
    ∃ g : (H.expand B).Words, (H.expand B).rms g ≤ L * H.rms w + δ := by
  choose f hf using fun i => (B i).extend hR (w i)
  refine ⟨fun x => f x.1 x.2,?_⟩
  change Real.sqrt (∑ x : (Σ i, (B i).Child),
    H.prob x.1 * (B x.1).prob x.2 * (f x.1 x.2).error) ≤ _
  simp only [Fintype.sum_sigma,mul_assoc,← Finset.mul_sum]
  refine rms_step H.prob H.nonneg H.mass _ (fun i => (w i).error)
    (fun i => (w i).error_nonneg) hl hd ?_
  exact fun i => (hf i).trans (add_le_add
    (mul_le_mul_of_nonneg_right (hL i) (Real.sqrt_nonneg _)) (hδ i))

theorem EntropyHistory.Fits.extend {H : EntropyHistory e R U} {E : ℝ}
    (h : H.Fits E) (B : H.Layers) (hR : Tendsto R (U : Filter ℕ) atTop)
    {L δ : ℝ} (hl : 0 ≤ L) (hd : 0 ≤ δ)
    (hL : ∀ i, (B i).factor ≤ L) (hδ : ∀ i, (B i).surcharge ≤ δ) :
    (H.expand B).Fits (L * E + δ) := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨g,hg⟩ := H.extend B hR hl hd hL hδ w
  exact ⟨g,hg.trans (add_le_add (mul_le_mul_of_nonneg_left hw hl) le_rfl)⟩

end SarnakK.OrdinaryLaw
