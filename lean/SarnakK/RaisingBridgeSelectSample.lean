module

public import SarnakK.RaisingBridgeSecond
public import SarnakK.RaisingBridgeAuxiliary

/-!
# A selected finite model satisfying all change-of-law bounds

Given the original label maps, product density bound and the
one-residue overlap estimate, determine the conditioning subset.
All conditional pair bounds are conclusions, with explicit constants.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Information Real
open scoped Classical

variable {X O D : Type} [Fintype X] [Fintype D] {R L : D → Type}
    [∀ d, Fintype (R d)] [∀ d, Fintype (L d)]

variable (F : LabelData X R L) (Q : ResidueKernel F.u) {H W θ : ℝ}

def LabelData.control (H W : ℝ) : OverlapBounds (PairIndex X R L) where
  L := overlapAt Q.K
  A := Q.A
  B := H * (Q.C ^ 2 + W * Q.A * Q.C)
  C := Q.C
  M := √(H * (Q.C ^ 2 + W * Q.A * Q.C)) + Q.C
  hA := Q.hA
  hC := Q.hC
  hL := fun _ => Q.nonneg _ _ _ _
  hLA := fun _ => Q.bounded _ _ _ _

theorem select_sample (c : D → ℝ) (hH : 0 < H) (hd : ProductDensity F.p F.b F.u H)
    (hW : 0 ≤ W) (hw : ∀ i, F.w i ≤ W) (ht : 0 < θ)
    (hc : ∀ d, log (Fintype.card (R d × L d)) ≤ c d) :
    let Z := ∑ d, F.w d * c d
    ∃ G : Finset D, (∑ d ∈ G, c d) ≤ Z / θ ∧
      ∃ hJ : ∑ d, F.w d * residueKL F.p (F.b d) (revealLabels F.label G) (F.u d)
        ≤ W * (log H + Z / θ),
      PairBounds (sampledExperiment F (revealLabels F.label G) (F.control Q H W)
        (θ * Z) (W * (log H + Z / θ)) hJ) := by
  obtain ⟨G,hg,hJ,h⟩ := select_experiment F (F.control Q H W) c hH hd hW hw ht hc le_rfl
  exact ⟨G,hg,hJ,h (sampled_geometry F _ Q.K (F.control Q H W) _ _ hJ
    (F.second Q hH.le hd hw) Q.mean Q.symmetric (fun _ => rfl))⟩

end SarnakK.PrimeTransfer
