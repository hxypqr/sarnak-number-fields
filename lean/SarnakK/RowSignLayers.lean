module

public import SarnakK.RowSignAdmissible

/-!
# One finite carrier works for every candidate and every descent step
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter Topology PrimeTransfer OrdinaryLaw Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {P i H : ℕ} {Ω F S T : Finset (𝓞 K)}

theorem DyadicPair.side_eq {D : ℕ} (R : DyadicPair D P i) :
    R.small = paddedSide P / 2^i := by
  rw [R.eq,Nat.mul_div_cancel_left _ (by positivity)]

set_option maxHeartbeats 1500000 in
theorem cut_layers (Q U : BallSupply K) (D : ℕ) :
    ∀ᶠ P : ℕ in atTop, ∀ L Y : ℝ, ∀ F : Finset (𝓞 K),
    ∃ Ω₀ : Finset (𝓞 K), ∀ Ω : Finset (𝓞 K), Ω₀ ⊆ Ω →
    ∀ i : ↥(candidateRange D P), ∀ R : DyadicPair D P i.val,
      let V := annulus K (4*L) (R.small*Y)
      let W := annulus K (4*L) ((((2^i.val * paddedSide P):ℕ):ℝ)*Y)
      let A := U.T (2^i.val)
      let B := U.T (2^(i.val - bandIndex P))
      Layers Ω A B (Q.T P) F (F ∪ V) ∧
      hull A (annulus K (4*L) (paddedSide P*Y)) ⊆ Ω ∧
      hull A W ⊆ Ω ∧ hull B W ⊆ Ω ∧ V ⊆ Ω := by
  filter_upwards [dyadic_layers Q U D] with P hp L Y F
  let V (i : ℕ) := annulus K (4*L) (((paddedSide P / 2^i:ℕ):ℝ)*Y)
  let W (i : ℕ) := annulus K (4*L) (((2^i * paddedSide P:ℕ):ℝ)*Y)
  let A (i : ℕ) := U.T (2^i)
  let B (i : ℕ) := U.T (2^(i-bandIndex P))
  let C (i : ℕ) := hull (A i) (annulus K (4*L) (paddedSide P*Y))
  let E (i : ℕ) := (F ∪ V i) ∪ C i ∪ hull (A i) (W i) ∪ hull (B i) (W i)
  refine ⟨(candidateRange D P).biUnion E,?_⟩
  intro Ω hΩ i R
  have h : E i.val ⊆ Ω := fun _ hn => hΩ (Finset.mem_biUnion.mpr ⟨i.val,i.property,hn⟩)
  unfold E at h
  simp only [Finset.union_subset_iff] at h
  rw [R.side_eq]
  exact ⟨hp i Finset.subset_union_left (Finset.union_subset h.1.1.1.1 h.1.1.1.2),
    h.1.1.2,h.1.2,h.2,h.1.1.1.2⟩

end SarnakK.WeightedDescent.Harmonic
