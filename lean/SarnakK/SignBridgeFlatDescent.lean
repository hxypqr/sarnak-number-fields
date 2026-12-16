module

public import SarnakK.SignBridgeFlatFreeze
public import SarnakK.SignBridgeFlatAll

/-!
# Flattening by repeated common-value extraction and scalar displacement tests
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped BigOperators ComplexConjugate Classical

open Frequency RobustSet Overlap MeasureTheory

variable {Ω V J I ι : Type} [MeasurableSpace Ω] [Fintype I] [Fintype ι]
    {A : Finset V} {μ : Measure Ω}
    {G H : Finset ((↥A × J) × (↥A × J))} {Y N C W e K ρ L : ℝ}

variable {κ : Type} [Fintype κ] {M S η : ℝ} {d n : ℕ}
    {P : ↥A → Jet ι κ} {Δ : ((↥A × J) × (↥A × J)) → ι → ℝ}

set_option maxHeartbeats 2300000 in
theorem descent {m : ℝ} (hY : 0 < Y) (D : EdgeData μ I G Y N C W e)
    (hc : 0 < C) (hL : 0 < L) (hA : (A.card:ℝ) ≤ L*Y) (hN : 0 < N)
    (hb : 0 < m) (hcap : ∀ n ≤ d, overlap (Entries κ ι n) ≤ m)
    (hs : H ⊆ G) (hr : 0 < ρ) (hh : ρ*Y*N^2 ≤ (H.card:ℝ))
    (he : (1/Y)*(2*e^2)*W ≤ density C L m ρ (d+1)/(4*m*L))
    (hS : 0 ≤ S) (hδ : NoSlope G Δ Y N (density C L m ρ (d+1)) S)
    (hk : 1 ≤ K) (hm : 0 ≤ M) (hp : ∀ x, Along (P x) d)
    (ht : Matches H Δ P d K) (hv : Ends H fun x => Level (P x) (d+1) K M) :
    ∃ E ⊆ H, density C L m ρ (d+1)*Y*N^2 ≤ (E.card:ℝ) ∧
      ∃ a, Ends E fun x => Flat (P x) d K (cost ι K S M d) a := by
  have hK := zero_le_one.trans hk
  induction d generalizing H ρ M with
  | zero =>
    obtain ⟨E,hE,hsize,a,ha⟩ := freeze hY D hs hc hL hA hr hh hN (hcap 0 le_rfl)
      (he.trans (div_le_div_of_nonneg_right (density_le _ _ _ _ _) (by positivity)))
      hk hm hp ht hv
    refine ⟨E,hE,hsize,fun z => a (z,Fin.elim0),?_⟩
    intro g hg
    exact ⟨Flat.start (ha g hg).1 hK hm (hv g (hE hg)).1 _,
      Flat.start (ha g hg).2 hK hm (hv g (hE hg)).2 _⟩
  | succ d ih =>
    obtain ⟨E,hE,hsize,a,ha⟩ := freeze hY D hs hc hL hA hr hh hN (hcap (d+1) le_rfl)
      (he.trans (div_le_div_of_nonneg_right (density_le _ _ _ _ _) (by positivity)))
      hk hm hp ht hv
    have hmass : density C L m ρ (d+2)*Y*N^2 ≤ (E.card:ℝ) := by
      rw [density]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (density_le _ _ _ _ _)
        hY.le) (sq_nonneg N)).trans hsize
    have ht' : Matches E Δ P d K := fun g hg =>
      ⟨(ht _ (hE hg)).1,fun z n hn => (ht _ (hE hg)).2 z n (by omega)⟩
    have hp' : ∀ x, Along (P x) d := fun x z n hn => hp x z n (by omega)
    have hu : 0 ≤ 3*width ι K M := by unfold width; positivity
    have hv' : Ends E fun x => Level (P x) (d+1) K (nextBound ι K S M) :=
      hδ.descend (Finset.Subset.trans hE hs) hmass hk hu le_rfl hp' ht' ha
    obtain ⟨F,hF,hlarge,b,hf⟩ := ih (fun n hn => hcap n (by omega))
      (Finset.Subset.trans hE hs) (retain_pos hc hL hb hr) hsize he hδ
      (nextBound_nonneg ι hK hS hm) hp' ht' hv'
    refine ⟨F,Finset.Subset.trans hF hE,hlarge,b,?_⟩
    intro g hg
    have hcost := cost_nonneg ι hK hS (nextBound_nonneg ι hK hS hm) d
    exact ⟨(hf g hg).1.extend hm hcost (hv g (hE (hF hg))).1,
      (hf g hg).2.extend hm hcost (hv g (hE (hF hg))).2⟩

end SarnakK.Flatten
