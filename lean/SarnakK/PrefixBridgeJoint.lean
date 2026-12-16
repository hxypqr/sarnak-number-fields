module

public import SarnakK.PrefixBridgeActual
public import SarnakK.PrefixBridgeGrid

/-!
# Recovery from the two genuine layouts of a regular arithmetic run

The first and last blocks meet at the early stopping index. The
actual prefix variance, loss from cutting the seed and the two
prediction errors all fit within the one requested tolerance.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter NumberField MeasureTheory Hecke CellLaw PrimeTransfer Seed EntropyScale EntropyGrid
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {P : BallSupply K}
    {L : UpperBox e Ω R U P}
    {C L₁ : ℕ} {A : Source P} {G : Mesh K C L₁} {n : ℕ}
    {C₀ r₀ c t : ℝ} {N₀ : ℕ} {ε κ δ : ℝ}
    (Z : PrefixTarget L C₀ r₀ c t N₀ ε κ δ n) (s : Start e R U n r₀ δ) (B : Chain A G n)
local notation "dK" => Module.finrank ℚ K
local notation "ξ" => prefixSliceLoss e L.B C₀ r₀
local notation "j₀" => early (n : ℝ)
local notation "j₁" => depth (n : ℝ)

include Z in
set_option maxHeartbeats 12000000 in
theorem PrefixTarget.joint (hR : Tendsto R (U : Filter ℕ) atTop)
    (hP : ∀ N, ∀ p ∈ P.T N, ∀ x : Fin dK → ℝ, ‖timeMul e p x‖ ≤ 3 * (N : ℝ) * ‖x‖)
    (hB : B.first = initial n) (hg : (n : ℝ) ≤ s.g) (hL : 10 * slotCount n ≤ L₁)
    (F : EntropyRun ((s.cut.seed s.η).state s.W s.b) (B.plan s.cut.ceiling s.g) j₁)
    (X : EntropyLayout (EntropyHistory.start ((s.cut.seed s.η).state s.W s.b)) (F.schedule.history j₀))
    (Y : EntropyLayout (F.schedule.history j₀) (F.schedule.history j₁))
    (hX : X.Resolves)
    (hx : X.slots = B.block 0 (j₀ * EntropyScale.width n))
    (hy : Y.slots = B.block (j₀ * EntropyScale.width n) (prefixTail n))
    (hLow : ∀ i, Nonempty (PrefixWindow e
      ((F.schedule.history j₀).state (X.baseIndex i)).toEntropyWindow
      C₀ (Seed.radius s.P.D.m) r₀ ((Seed.radius s.P.D.m:ℝ)^2) (X.slots.spanSize i)))
    (hHigh : ∀ i b, Nonempty (PrefixWindow e
      ((F.schedule.history j₁).state (Y.suffix.join (X.baseIndex i,Y.index b))).toEntropyWindow
      C₀ (Seed.radius s.P.D.m) r₀ ((Seed.radius s.P.D.m:ℝ)^2)
        (X.slots.spanSize i * Y.slots.spanSize b)))
    (hM : (slow n)⁻¹ ≤ δ)
    (hMod : ξ * (slow n)^6 ≤ Real.exp ((B.plan s.cut.ceiling s.g).g j₀))
    (hLast : ξ * (slow n)^3 * (B.height j₀ : ℝ)^6 ≤ Real.exp ((B.plan s.cut.ceiling s.g).g j₁))
    (hLarge : (slow n)^2 ≤ B.height j₀)
    (hCost : ∀ b, Y.slots.penalty b ≤ slow n)
    (hLog : ∀ b, κ * (1 + Real.log (Y.slots.spanSize b)) ≤ slow n) :
    ∃ (N : ℕ) (H W : ℝ) (D : PrefixStage L N), N₀ ≤ N ∧ 1 ≤ H ∧ 1 ≤ W ∧
      Real.log N / H ≤ ε ∧ (H^5 * W) * Real.log N / (N : ℝ)^dK ≤ ε ∧
      D.Control c t H W ε := by
  obtain ⟨hcap,hcap',hsize,hA,hheight,hmin⟩ := Z.grid s B hB
  have seed := B.prefix_seeds s.P hL hcap hx
  obtain ⟨tail⟩ := B.prefix_suffix hL hy Z.sparse Z.thin hCost
  obtain ⟨hj,ht,h⟩ := Z.threshold (B.height j₀) hmin
  obtain ⟨top⟩ := h Y.slots _ tail hLog
  have h₀ := prefix_slots B.one
  have h₁ := B.prefix_sparse Z.sparse hx
    (by rw [zero_add]; exact (Nat.le_add_right _ _).trans h₀.le)
  have h₂ := B.prefix_sparse Z.sparse hy h₀.le
  have hδ : δ ≤ ε := by linarith only [Z.small,Z.target]
  have hu : t ≤ (B.height j₀ : ℝ)^2 := ht.trans
    (le_self_pow₀ (by linarith only [hj]) (by decide))
  have hb : t * (B.height j₀ : ℝ) ≤ (B.height j₀ : ℝ)^3 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  have hd : (2:ℝ)^dK ≤ (B.height j₀ : ℝ)^3 :=
    Z.caps.volume.trans (ht.trans (le_self_pow₀ (by linarith only [hj]) (by decide)))
  have hm := early_le_depth B.one
  have he := F.prefix_error (B.regular _ _ hg) tail
    (show 0 ≤ prefixRowPrice dK (prefixPadding e) by unfold prefixRowPrice; positivity)
    (zero_le_one.trans Z.price) (PrefixSizing.nonneg L hsize)
    (zero_le_one.trans Z.row.count_ge) hM Z.total h₂ j₀ hm
  obtain ⟨N,hN,W,D,hW,hρ,hσ,hD⟩ := F.schedule.actual_stage L s.cut s.η hR F.start
    ⟨s.word,s.err⟩ j₀ hm X Y seed hX le_rfl (fun _ => rfl) Z.row tail top Z.balance
    hsize hA hLow hHigh hP Z.caps hj hcap' hb hd (hheight _ hx)
    (F.rate hm) (F.rate le_rfl) hMod hLast hLarge (h₁.trans Z.thin)
    (Z.small.le.trans hδ) ((mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 12)).trans Z.target)
    (s.loss.trans hδ) (he.trans Z.error)
  exact ⟨N,B.height j₀,W,D,hN,by linarith only [hj],hW,hρ.trans (hM.trans hδ),
    hσ.trans (hM.trans hδ),hD⟩

end SarnakK.OrdinaryLaw
