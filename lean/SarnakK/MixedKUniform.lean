module

public import SarnakK.RowsKTarget
public import SarnakK.MixedKProfile

/-!
# A common lifting schedule for all smaller horizontal ranks

The finite dependent sum preserves the exact lifting request in each
rank. The three exponent bounds are the maxima for that finite family.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open MarkGraph OrdinaryLaw Filter Flatten

set_option maxHeartbeats 1800000 in
theorem uniform_rows {e : Coordinates K} {cost : LiftRequest → LiftBudget}
    {B r s p : ℕ} (h : ∀ r' < r, FixedRows e cost B r' s p) :
    ∃ (n₀ j₀ q : ℕ) (κ : Type) (_ : Fintype κ) (req : κ → LiftRequest),
  ∀ (R : ArchPeriod K) (P : BallSupply K) {a b : ℕ}, 0 < a → 1 < b →
    ∀ J₀ v : ℕ, 0 < v → ∀ L R₀ C α γ d M₀ : ℝ,
    0 < L → 0 < R₀ → 0 < C → 0 < α → 0 < γ → 0 < d → 0 < M₀ →
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D j : ℕ}, MarkedWindow a b B J₀ i u H X →
      i+1 ≤ D → D^n₀ ≤ 2^i → j₀ ≤ j →
      let h := v*H
      let T := X/(h:ℝ)
      let Y := T^dK
      ∀ {Z : Finset (𝓞 K)} {E G : Arcs Z (P.T (2^u))} {f : ↥Z → 𝓞 K → ℂ}
        {N : ℕ} {θ : ℝ},
      Rich Z (P.T (2^u)) E f h (2^u) N L X R₀ C θ → 0 < (P.T (2^u)).card →
      R.JointPackets E (α*Y) M₀ (γ*Y) (primeError (2^u)) X (d*X/h) j →
      (∀ i, LiftsOn e E X h D B (req i) (cost (req i))) →
      ∀ {r' : ℕ}, r' < r → ∀ {A : Stage e r'} {S : Finset (𝓞 K)} {τ H₀ T₀ : ℝ}
        {z : 𝓞 K → MvPolynomial J ℝ} {m : ℕ},
      G ⊆ E → Network G S τ → 1 ≤ τ*(D:ℝ)^p → Ends G (fun x => x.val ∈ S) →
      A.h = (h:ℝ) → A.d = s → A.law.B ≠ 0 → A.law.scale ≤ (D:ℝ)^p →
      Model A S z H₀ → RawBook A G s m T₀ → 0 < m → m ≤ D^p →
      1 ≤ T₀ → T₀ ≤ (D:ℝ)^p →
      ∃ n : ℕ, 0 < n ∧ n ≤ D^q ∧ RowRelation A S n ((D:ℝ)^q) := by
  have hf (i : Fin r) := h i.val i.isLt
  unfold FixedRows at hf
  choose n j q req hreq using hf
  refine ⟨rankMax n,rankMax j,rankMax q,RankSchedule r,inferInstance,rankRequests req,?_⟩
  intro R P a b ha hb J₀ v hv L R₀ C α γ d M₀ hL hr hc hα hγ hd hM
  have hstage (i : Fin r) :=
    hreq i R P ha hb J₀ v hv L R₀ C α γ d M₀ hL hr hc hα hγ hd hM
  filter_upwards [eventually_all.mpr hstage] with X hx
  intro i u H D j' hw hi hpow hj h T Y Z E G f N θ rich hcard packet lifts r' hr'
    A S τ H₀ T₀ z m hG hn hτ hend hh hs hlaw hscale hm hraw hm₀ hm' hT₀ hT₀'
  let a' : Fin r := ⟨r',hr'⟩
  have hd₀ : 0 < D := by omega
  have hpow' := (Nat.pow_le_pow_right hd₀ (le_rankMax n a')).trans hpow
  have hj' := (le_rankMax j a').trans hj
  exact raise_rows hd₀ (le_rankMax q a')
    (hx a' hw hi hpow' hj' rich hcard packet (fun i => lifts ⟨a',i⟩) hG hn hτ hend
      hh hs hlaw hscale hm hraw hm₀ hm' hT₀ hT₀')

end SarnakK.PrimeTransfer.ArchPeriod
