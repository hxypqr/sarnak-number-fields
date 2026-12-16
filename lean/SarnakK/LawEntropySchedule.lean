module

public import SarnakK.LawEntropyHistory

/-!
# Iteration through an arbitrary finite number of stages

The only links between histories are the actual refinements by their
specified cells. No hypothesis asks for any intermediate dictionaries
or messages. The initial word may be obtained from the seed construction.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}

/-- The data outside the first n transitions are never used. -/
structure EntropySchedule (e : Coordinates K) (R : ℕ → ℝ) (U : Ultrafilter ℕ)
    (n : ℕ) where
  history : ℕ → EntropyHistory e R U
  layer : ∀ j, j < n → (history j).Layers
  link : ∀ j (hj : j < n), history (j+1) = (history j).expand (layer j hj)
  L : ℕ → ℝ
  δ : ℕ → ℝ
  growth : ∀ j < n, 1 ≤ L j
  nonneg : ∀ j < n, 0 ≤ δ j
  factor : ∀ j (hj : j < n) i, (layer j hj i).factor ≤ L j
  loss : ∀ j (hj : j < n) i, (layer j hj i).surcharge ≤ δ j

variable {n : ℕ} (S : EntropySchedule e R U n)

def EntropySchedule.bound (E : ℝ) (m : ℕ) :=
  (∏ j ∈ Finset.range m, S.L j) * (E + ∑ j ∈ Finset.range m, S.δ j)

theorem EntropySchedule.iterate (hR : Tendsto R (U : Filter ℕ) atTop)
    {E : ℝ} (h : (S.history 0).Fits E) (m : ℕ) (hm : m ≤ n) :
    (S.history m).Fits (S.bound E m) := by
  let a : ℕ → ℝ := Nat.rec E (fun j b => S.L j * b + S.δ j)
  have ht (k : ℕ) (hk : k ≤ n) : (S.history k).Fits (a k) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      have hk' : k < n := hk
      rw [S.link k hk']
      exact (ih hk'.le).extend (S.layer k hk') hR
        (zero_le_one.trans (S.growth k hk')) (S.nonneg k hk') (S.factor k hk') (S.loss k hk')
  exact (ht m hm).mono (iterate_rms m a S.L S.δ
    (fun j hj => S.growth j (hj.trans_le hm)) (fun j hj => S.nonneg j (hj.trans_le hm))
    (fun _ _ => le_rfl))

theorem EntropySchedule.from_seed (hR : Tendsto R (U : Filter ℕ) atTop)
    {A : EntropyState e R U} (h0 : S.history 0 = EntropyHistory.start A)
    {E : ℝ} (h : ∃ w : EntropyWord A, w.error ≤ E) (m : ℕ) (hm : m ≤ n) :
    (S.history m).Fits (S.bound (Real.sqrt E) m) := by
  obtain ⟨w,hw⟩ := h
  refine S.iterate hR ?_ m hm
  rw [h0]
  exact EntropyHistory.start_fits w hw

theorem EntropyHistory.Fits.dictionaries {H : EntropyHistory e R U} {b : ℝ}
    (h : H.Fits b) :
    ∃ D : ∀ i, Finset ((H.state i).V → ℝ),
      (∀ i, (D i).Nonempty) ∧
      (∀ i, Real.log (2 * ((D i).card : ℝ)) ≤ (H.state i).budget) ∧
      (∀ i, ∀ w ∈ D i, ∀ x, |w x| ≤ 1) ∧
      ∃ g : ∀ i, TimedOrbit K → (H.state i).V → ℝ,
        (∀ i, Measurable (g i)) ∧ (∀ i y, g i y ∈ D i) ∧
        (∑ i, H.prob i * wordError e (H.state i).law (H.state i).q (H.state i).ne
          (H.state i).W (H.state i).site (g i)) ≤ b^2 := by
  obtain ⟨w,hw⟩ := h
  exact ⟨fun i => (w i).words,fun i => (w i).nonempty,fun i => (w i).cost,
    fun i => (w i).bound,fun i => (w i).pick,fun i => (w i).measurable,
    fun i => (w i).mem,(Real.sqrt_le_iff.mp hw).2⟩

end SarnakK.OrdinaryLaw
