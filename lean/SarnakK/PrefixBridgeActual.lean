module

public import SarnakK.PrefixBridgeDensity
public import SarnakK.PrefixBridgeIndexed
public import SarnakK.PrefixBridgeSuffix
public import SarnakK.PrefixBridgeDisjoint
public import SarnakK.PrefixBridgePeriodCost
public import SarnakK.RowBridgeRateStage

/-!
# A recovery stage on the actual arithmetic windows

The suffix is selected after fitting. Its prime radius controls
both the storage allowance and the two small ratios needed to pass
to a sequence. All windows, residue periods and row costs in the
construction come from the seed, the two layouts and the supply.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter NumberField MeasureTheory Hecke CellLaw PrimeTransfer Seed RecordFit
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {P : BallSupply K}
    {n : ℕ} (H : EntropySchedule e R U n) (L : UpperBox e Ω R U P)
    {a : 𝓞 K} {l : ℕ} {α γ : ℝ} {G : Prepared a l α γ}
    (Q : CutData G.D) (η : ProductIndex K → (𝓞 K)ˣ)
    {A : EntropyState e R U} {c t : ℝ}
    {C₀ r₀ : ℝ}

local notation "dK" => Module.finrank ℚ K
local notation "T" => (radius G.D.m : ℝ)
local notation "ξ" => prefixSliceLoss e L.B C₀ r₀

set_option maxHeartbeats 15000000 in
theorem EntropySchedule.actual_stage (hR : Tendsto R (U : Filter ℕ) atTop)
    (h0 : H.history 0 = EntropyHistory.start A)
    {E : ℝ} (h : ∃ g : EntropyWord A, g.error ≤ E) (m : ℕ) (hm : m ≤ n)
    (C : EntropyLayout (EntropyHistory.start A) (H.history m))
    (D : EntropyLayout (H.history m) (H.history n))
    (B : PrefixSeeds G C.slots) (hC : C.Resolves)
    (hq : (Q.seed η).q ≤ A.q)
    (hw : ∀ x, firstWeight (G.D.period η) (G.D.family η) id G.D.mass Q.U Q.V
      (Ideal.Quotient.mk (G.D.period η) x) = A.value x)
    (R₀ : RowAnalysis e) {J N₀ : ℕ} {M d ε : ℝ}
    (Y : PrefixSuffix D.slots J M) (Z : PrefixTop R₀ P D.slots J N₀ M d)
    (hc : 1 ≤ C₀) (V : PrefixSizing e L.B C₀ T r₀ (T^2) (prefixFactor e))
    (hA : prefixSeedScale K G.D.m ≤ prefixDensity e C₀ G.D.m)
    (hLow : ∀ j, Nonempty (PrefixWindow e
      ((H.history m).state (C.baseIndex j)).toEntropyWindow
      C₀ T r₀ (T^2) (C.slots.spanSize j)))
    (hHigh : ∀ j b, Nonempty (PrefixWindow e
      ((H.history n).state (D.suffix.join (C.baseIndex j,D.index b))).toEntropyWindow
      C₀ T r₀ (T^2) (C.slots.spanSize j * D.slots.spanSize b)))
    (hP : ∀ N, ∀ p ∈ P.T N, ∀ x : Fin dK → ℝ, ‖timeMul e p x‖ ≤ 3 * (N : ℝ) * ‖x‖)
    (K₀ : PrefixCaps e c t)
    (hJ : 2 ≤ (J : ℝ)) (hcap : (normCap K G.D.m : ℝ) ≤ J)
    (hbase : t * (J : ℝ) ≤ (J : ℝ)^3) (h2 : (2:ℝ)^dK ≤ (J : ℝ)^3)
    (hHeight : ∀ j, (T^2)^dK * C.slots.spanSize j ≤ J)
    {a₁ a₂ g f : ℝ}
    (hLo : ∀ i, ((H.history m).state i).Rate a₁ g)
    (hUp : ∀ i, ((H.history n).state i).Rate a₂ f)
    (hMod : ξ * M^6 ≤ Real.exp g) (hLast : ξ * M^3 * (J : ℝ)^6 ≤ Real.exp f)
    (hLarge : M^2 ≤ J)
    (hsmall : ∑ s, (C.slots.v s)⁻¹ ≤ 1/12)
    (hε : 0 ≤ ε) (hvar : 12 * ∑ s, (C.slots.v s)⁻¹ ≤ ε)
    (hmiss : Q.lowerError + Q.upperError ≤ ε)
    (hError : mixedCost (prefixRowPrice dK (prefixPadding e)) (12 * ∑ s, (D.slots.v s)⁻¹) d
      (ξ * (H.bound (Real.sqrt E) n)^2) (ξ * (H.bound (Real.sqrt E) m)^2) +
        (456 * M⁻¹ + 36000 * R₀.C * M⁻¹) ≤ ε) :
    ∃ N ≥ N₀, ∃ W : ℝ, ∃ X : PrefixStage L N,
      1 ≤ W ∧ Real.log N / J ≤ M⁻¹ ∧
      ((J : ℝ)^5 * W) * Real.log N / (N : ℝ)^dK ≤ M⁻¹ ∧ X.Control c t J W ε := by
  obtain ⟨θ,⟨z⟩⟩ := B.design Q η e hA
  let F := (B.frame Q η).rotate θ
  have h₁ : 1 ≤ (J : ℝ) := by linarith only [hJ]
  have hv : 0 ≤ ξ := PrefixSizing.nonneg L V
  have hN (b) := (Z.row b).positive
  obtain ⟨lo,hlo⟩ := PrefixDesign.lower_slices L C z V hR hLow
  obtain ⟨up,hup⟩ := PrefixDesign.upper_slices L C D z V hR D.slots.prefixN hN Z.round hHigh
  have hsize := z.height hc hHeight
  have hseed : PrefixSmooth F.c ((J : ℝ)^3) := by
    intro p hp hd
    exact (prefix_period_smooth G η p hp hd).trans (hcap.trans (le_self_pow₀ h₁ (by decide)))
  have hcost : Real.log (Ideal.absNorm F.c) ≤ t * ((J : ℝ) * Real.log (2*J)) :=
    (prefix_period_cost G η K₀.count h₁ hcap).trans
      (mul_le_mul_of_nonneg_right K₀.period
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith only [hJ]))))
  obtain ⟨h₃,h₄⟩ := C.prefix_disjoint F hC hq (P := P) D.slots D.slots.prefixN Z.nonempty hN
    hseed (fun u => (z.norm K₀ (fun j => (hsize j).1) u).trans hbase)
    Y.prime Y.cut Z.gap
  have hgeom (b) (hw' : 1 ≤ finalWordBound M J ((D.slots.prefixN b : ℝ)^dK)) :=
    PrefixDesign.geometry L z K₀ (hN b) (hP _) hseed (fun j => (hsize j).1)
      h₁ hw' h2 hbase (Z.gap b) hε (prefix_seed_injective Q η)
      (B.law Q η) ((B.variance Q η hsmall).trans hvar) ((B.missing Q η).trans hmiss)
  obtain ⟨b,X,hX⟩ := H.produce_rate_stage L hR h0 h m hm C D F hC hq hw hv hv lo up
    (prefixBands P D.slots.prefixN Z.nonempty) h₃ h₄ Y.pair Y.small Z.cost
    D.slots.prefixN z.k (fun j b => z.side j (D.slots.prefixN b)) (fun _ => rfl)
    R₀ Z.row hgeom Y.count Y.prime Y.cut Z.gap Z.round Y.width Y.penalty hLo hUp
    hMod hLast hLarge le_rfl hJ Y.generated hseed hbase h2 K₀.atom hcost
    (fun j => prefixDensity e C₀ G.D.m * C.slots.spanSize j) z.q z.large z.lower
    (fun j b => z.upper j _ (hN b)) (fun j => (hsize j).2) z.pos hlo hup hError
  exact ⟨_,Z.large b,_,X,hX⟩

end SarnakK.OrdinaryLaw
