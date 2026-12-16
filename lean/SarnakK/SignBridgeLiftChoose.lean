module

public import SarnakK.SignBridgeLiftStored
public import SarnakK.SignBridgeLiftReach

/-!
# Single-step lifting with an adaptive core and a fixed spectral error
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype P] {S I : Finset V} {G H : Graph ↥I P}
    {M N : ℝ}

variable {χ : P → ℕ} {R : ℕ → Point ↥I P → Point ↥I P → Prop}
    {L : Point ↥I P → Point ↥I P → Prop} {W k J m r j b d : ℕ} {c : P}
    {X : ↥I → Finset ℕ} {σ t₀ t β C ε δ : ℝ}
    {U V' : Finset ↥S} {Z : ℕ → Finset ↥S}

set_option maxHeartbeats 1600000 in
theorem Frame.choose (h : Frame G χ R L W k J)
    (fee : Toll (Fintype.card P) W k J b d σ t₀ t β C ε δ)
    (hc : colourCap χ d Finset.univ) (hX : ∀ x, (X x).card ≤ b)
    (hM : 0 < M) (hcap : (I.card:ℝ) ≤ M) (hs : S ⊆ I)
    (hg : OnVertices G ((Z 4).image Subtype.val))
    (hr : LiftRegion (1/M) σ t₀ t β (labelKernel G projected S M (Fintype.card P)) U V' Z)
    (E : ↥S → ↥S → ℝ)
    (hdom : ∀ x y, labelKernel G projected S M (Fintype.card P) x y ≤ C + E x y)
    (hE : ∀ f : ↥S → ℝ, |1/M * ∑ x, f x * step (1/M) E f x| ≤ ε * (1/M * ∑ x, f x^2)) :
    ∃ H : Graph ↥I P, Simple H ∧ ((G \ H).card:ℝ) ≤ δ*M*(Fintype.card P:ℝ)^2 ∧
      ∃ c S, Picked G H χ X (R 51) c S := by
  obtain ⟨F⟩ := fee
  obtain ⟨D⟩ := h.covers F.cut F.cover F.mult F.overlap
  obtain ⟨hn,hd⟩ := starting_fans (hg.weaken (image_sub _)) hs hM F.primes F.left hr
  have hI : (Fintype.card ↥I:ℝ) ≤ M := by simpa using hcap
  obtain ⟨c,hc',hh,hk⟩ := h.select D F.loss F.nonneg X hX hc F.classes F.primes F.left.le
    hn hI F.seeds F.density F.diagonal hd hM F.upos F.vpos F.positive F.budget F.gap
  obtain ⟨A,ha,hsize,hstore⟩ := initial_storage hs hM hc'
  let H := retained G χ X D F.j F.u c
  let K := retained G χ X D F.j F.v c
  let T := accessible H K M (Fintype.card P) A (Z 4)
  refine ⟨induced K projected (T.image Subtype.val),
    h.toSimple.retained.restrict _,?_,c,_,h.pick_on_reached F D hc hX hs M A (Z 4) hstore⟩
  refine h.toSimple.reach_loss (H := H) (K := K) F hM hs hg hr E hdom hE
    retained_sub retained_sub ?_ ?_ ha hsize
  · convert hh using 1
    congr!
  convert hk using 1
  congr!

end SarnakK.SimLift
