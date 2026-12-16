module

public import SarnakK.PhaseKJets
public import SarnakK.PlaneKShift

/-!
# Recentring the scalar corrections on the actual vertex windows
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

open SimLift MarkGraph Flatten OrdinaryLaw Malcev


open Filter

variable {a b : ℕ} {R : ArchPeriod K}


set_option maxHeartbeats 2000000 in
theorem good_of_shifted_jets (R : ArchPeriod K) (A : BallSupply K) (e : Coordinates K)
    (ha : 0 < a) (hb : 1 < b) (B J₀ : ℕ)
    {L β R₀ C M₀ α γ δ : ℝ} (hL : 1 < L) (hβ : 0 < β) (hr : 0 < R₀)
    (hc : 0 < C) (hm₀ : 0 < M₀) (hα : 0 < α) (hγ : 0 < γ) (hd : 0 < δ)
    : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t d u₀ : ℕ, 0 < t →
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D j₀ : ℕ}, MarkedWindow a b B J₀ i u H X →
      i+1 ≤ D → D^(slopePower t d*100) ≤ 2^i → 2 ≤ j₀ →
      let h := enlargement β*H
      let T := X/(h:ℝ)
      let Y := α*T^dK
      ∀ {Z : Finset (𝓞 K)} {E : Arcs Z (A.T (2^u))} {F₀ : ↥Z → 𝓞 K → ℂ}
        {N : ℕ} {θ : ℝ},
      Rich Z (A.T (2^u)) E F₀ h (2^u) N (2*L) X R₀ C θ → 0 < (A.T (2^u)).card →
      R.JointPackets E Y M₀ (γ*T^dK) (primeError (2^u)) X (δ*X/h) j₀ →
      ∀ {ι : Type} {I : ι → Set (𝓞 K)} {x : ι → 𝓞 K}
        {p : Presentation} {𝓜 : Realization p} {j : Fin p.dim} {l : ℤ} {s : ℕ}
        {F : ι → Space p.dim → ℂ} {g : ι → Fin p.dim → MvPolynomial J ℝ},
      NilSize 𝓜 s D → (∀ i, i ≤ j) → SingleCenter 𝓜 j →
      (∀ x y : 𝓜.G, Commute x y) → (∀ i, p.chart.Observable p.L (F i)) →
      (∀ i x t, F i (𝓜.law.coord (x*𝓜.law.axis j t)) =
        fourier l (t : AddCircle (1:ℝ)) * F i (𝓜.law.coord x)) →

      ∀ {idx : ↥Z → ι} {c : ℝ} {k : ℕ}, Function.Injective idx →
      (∀ z, z.val = x (idx z) + centredOffset e (β*H)) → CutWindows e x I L X H β c k →
      ScalarJets e E (fun z => MvPolynomial.C (l:ℝ)*g (idx z) j)
        X T Y A₀ D t d u₀ →
      GoodVertices e x I (fun i n => F i (coords (g i) (rawTime e n))) X H D
        (totalPower t d) (rowPower t d u₀) := by
  obtain ⟨A₀,hA₀,hshift⟩ := shifted_windows e hL hβ B J₀
  refine ⟨A₀,hA₀,fun t d u₀ ht => ?_⟩
  have hl : 0 < 2*L := by linarith
  filter_upwards [hshift,good_of_scalar_jets R A ha hb B J₀ (enlargement β)
    (enlargement_pos _) hl hl hr hc hm₀ hα hγ hd t d u₀ ht,eventually_gt_atTop (0:ℝ)]
    with X hy hx hX
  intro i u H D j₀ hw hi hpow hj₀ h T Y Z E F₀ N θ rich hcard packet ι I x p 𝓜 j l s F g
    hm hj hsc hab hf hfreq idx c k hin hz hcut hjets
  have hH : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) hw.side_lower
  have hh : H ≤ h := Nat.le_mul_of_pos_left _ (enlargement_pos _)
  have hT : 0 < T := div_pos hX (hH.trans_le (Nat.cast_le.mpr hh))
  have ht' : T ≤ X/H := div_le_div_of_nonneg_left hX.le hH (Nat.cast_le.mpr hh)
  have hchart := (hy hw hcut).1 hT ht'
  apply (hy hw hcut).2
  exact hx hw hi hpow hj₀ rich hcard packet hm hj hsc hab hf hfreq hin hz hA₀
    (fun i => (hchart i).2) (fun i => (hchart i).1) hjets

end SarnakK.PrimeTransfer.ArchPeriod
