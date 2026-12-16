module

public import SarnakK.SignBridgeGraphReady

/-!
# From large total correlations to a graph on the original indexed tests
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

set_option maxHeartbeats 1400000 in
theorem rich_of_windows (e : Coordinates K) {c β : ℝ} (hc : 0 < c) (hb : 0 ≤ β)
    {N : ℕ} (hN : 0 < N) :
    ∃ T : ℕ, 0 < T ∧ ∀ {ι : Type} [Fintype ι] {x : ι → 𝓞 K} {I : ι → Set (𝓞 K)}
      {ψ F : ι → 𝓞 K → ℂ} {S : Set (𝓞 K → ℂ)} {k J i u H D : ℕ}
      {L X B C M δ θ : ℝ} {A : BallSupply K} {P : Finset (𝓞 K)},
    Ready e A P J i u H N L X β B C M δ θ →
    (∀ f ∈ S, ∀ n, ‖f n‖ ≤ 1) →
    MarkDeletion e S k (enlargement β*H) N (2*L) X θ P (A.T (2^u)) J (2^u) →
    CutWindows e x I L X H β c k → (∀ j, (fun n => ψ j n * F j n) ∈ S) →
    0 < D → (T:ℝ)*δ*D < 1 →
    X^dK/(D:ℝ) ≤ windowTotal I L X (markedSignal A P J u) ψ F →
    ∃ Z : Finset (𝓞 K), ∃ idx : ↥Z → ι, Function.Injective idx ∧
      (∀ z, z.val = x (idx z) + centredOffset e (β*H)) ∧
      ∃ E, Rich Z (A.T (2^u)) E (fun z => piece I ψ F (idx z))
        (enlargement β*H) (2^u) N (2*L) X B C θ := by
  obtain ⟨T,hT,h⟩ := select_windows e hc hb hN
  refine ⟨T,hT,?_⟩
  intro ι inst x I ψ F S k J i u H D L X B C M δ θ A P hr hu herr W hf hD hδ htotal
  have hH := lt_of_lt_of_le (by positivity) hr.side
  obtain ⟨Z,hz,idx,hi,he,hs,hcut,ht⟩ :=
    h (f := markedSignal A P J u) hH W hr.inside hr.plus hf
  refine ⟨Z,idx,hi,he,_,hr.rich hu herr hz hs hcut ?_⟩
  have hX := hr.outer
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg T : 0 ≤ (T:ℝ))
  refine lt_of_lt_of_le ?_ (htotal.trans ht)
  rw [lt_div_iff₀ (Nat.cast_pos.mpr hD)]
  calc
    _ = (T*δ*D) * X^dK := by ring
    _ < _ := mul_lt_of_lt_one_left (by positivity) hδ

end SarnakK.PrimeTransfer.MarkGraph
