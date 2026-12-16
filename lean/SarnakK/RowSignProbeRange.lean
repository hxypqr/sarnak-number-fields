module

public import SarnakK.RowSignOrder
public import SarnakK.RowSignProbeWhere
public import SarnakK.CornerRange
public import SarnakK.MarkWaveProbe

/-!
# Combining the two admissible side ranges with one list of probes
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open scoped Classical BigOperators ComplexConjugate

open NumberField Hecke Malcev
variable {K : Type} [Field K] [NumberField K]

def ShortProbeAt (A : BallSupply K) (e : Coordinates K) (s : ℕ) : Prop :=
  ∀ {C : ℝ}, 1 ≤ C → ∀ {u : ℕ → ℕ}, TowerBound u → (∀ n, 0 < u n) →
    ∀ {η : ℕ → ℝ}, RealTowerBound (fun n => (η n)⁻¹) → (∀ n, 0 < η n) →
    ∃ z : ℕ → ℕ, TowerBound z ∧ (∀ n, 0 < z n) ∧
    ∀ n i : ℕ, z n ≤ i →
      ∀ {S : Set (𝓞 K → ℂ)} {k : ℕ} {τ : ℝ}
        {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ : ℝ} {h : ℕ}
        {W : Set (↥(cube e (2^i*h)) → ℂ)},
      A.Cell i ξ (u n : ℝ)⁻¹ P → (i+1)^7 ≤ h → h ≤ (i+1)^19 →
      LocalProbe e S k P (2^i*h) s (u n : ℝ)⁻¹ (η n) →
      GlobalProbe e (2^i*h) (2^s) W (z n : ℝ)⁻¹ τ →
      DetectRows (cubeClasses e P (2^i*h)) (cutRows e S k P (2^i*h))
        W (u n : ℝ)⁻¹ τ (ratio K i) (C*u n)

theorem probe_of_short_at {A : BallSupply K} {e : Coordinates K} {S : Set (𝓞 K → ℂ)}
    {Φ : Finset Letter → ℕ → Prop} {s : ℕ} (hs : 0 < s)
    (hloc : RangeLocal A e S s) (hglob : QuantitativeProbeAt e Φ (2^s))
    (hshort : ShortProbeAt A e s) : RangeProbeOn A e S Φ := by
  intro C hC u hu hp
  obtain ⟨η,T,hη,hη',hT,hl⟩ := hloc u hu hp
  obtain ⟨v,hv,hvp,hv'⟩ := hshort hC hu hp hη' hη
  obtain ⟨w,hw,hwp,hw'⟩ := long_probe_succ A e hs hC hu hp hη' hη
  let z (n : ℕ) := max (v n) (w n)
  have hz : TowerBound z := hv.maximum hw
  have hzp (n) : 0 < z n := (hvp n).trans_le (le_max_left _ _)
  obtain ⟨U,b,t,τ,hb,ht,hτ,hτ',hU,hΦ,hg⟩ := hglob z hz hzp
  refine ⟨U,b,fun n => max (T n) (max (z n) (t n)),τ,
    hb,hT.maximum (hz.maximum ht),hτ,hτ',hU,hΦ,?_⟩
  intro n i hi k _ hk P hP ξ r hcell hside
  obtain ⟨hTi,hzi,hti⟩ : T n ≤ i ∧ z n ≤ i ∧ t n ≤ i := by
    simpa only [max_le_iff] using hi
  have hg' := hg n (2^i*r) (hti.trans (Nat.lt_two_pow_self.le.trans
    (Nat.le_mul_of_pos_right _ hside.pos)))
  have hlocal := hl n i hTi k hk P hcell.1 r hside
  rcases hside.2 with ⟨h₁,h₂⟩|h
  · refine hv' n i ((le_max_left _ _).trans hzi) hcell h₁ h₂ hlocal ?_
    intro F hF hU'
    exact hg' F hF ((inv_anti₀ (Nat.cast_pos.mpr (hvp n))
      (Nat.cast_le.mpr (le_max_left _ _))).trans hU')
  refine hw' n i ((le_max_right _ _).trans hzi) hcell h hlocal ?_
  intro F hF hU'
  exact hg' F hF ((inv_anti₀ (Nat.cast_pos.mpr (hwp n))
    (Nat.cast_le.mpr (le_max_right _ _))).trans hU')

theorem probe_of_short {A : BallSupply K} {e : Coordinates K} {S : Set (𝓞 K → ℂ)}
    {Φ : Finset Letter → ℕ → Prop} {s : ℕ} (hs : 0 < s)
    (hloc : RangeLocal A e S s) (hglob : QuantitativeProbeWhere e Φ)
    (hshort : ShortProbeAt A e s) : RangeProbeOn A e S Φ :=
  probe_of_short_at hs hloc (hglob _ (by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hs)) hshort

end SarnakK.PrimeTransfer.MarkWave
