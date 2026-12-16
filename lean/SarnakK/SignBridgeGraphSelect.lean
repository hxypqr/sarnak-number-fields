module

public import SarnakK.SignBridgeGraphPiece

/-!
# Selecting spaced local words while retaining their original trajectories
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem select_windows (e : Coordinates K) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    {N : ℕ} (hN : 0 < N) :
    ∃ A : ℕ, 0 < A ∧ ∀ {ι : Type} [Fintype ι] {x : ι → 𝓞 K} {I : ι → Set (𝓞 K)}
      {L X : ℝ} {H k : ℕ} {S : Set (𝓞 K → ℂ)} {ψ F : ι → 𝓞 K → ℂ} {f : 𝓞 K → ℂ},
      0 < H → CutWindows e x I L X H B c k →
      (∀ z ∈ annulus K L X, ∀ n, n-z ∈ centredBox e (B*H) → n ∈ annulus K (2*L) X) →
      (∀ z ∈ annulus K (2*L) X, ∀ v ∈ cube e (enlargement B*H),
        z+v ∈ annulus K (2*(2*L)) X) →
      (∀ i, (fun n => ψ i n * F i n) ∈ S) →
      ∃ Z ⊆ annulus K (2*L) X, ∃ idx : ↥Z → ι, Function.Injective idx ∧
        (∀ z, z.val = x (idx z) + centredOffset e (B*H)) ∧
        SeparatedCentres Z (N*(enlargement B*H)) ∧
        (∀ z, LocalCut e S k (enlargement B*H) z.val (piece I ψ F (idx z))) ∧
        windowTotal I L X f ψ F ≤ A * ∑ z, ‖∑ n ∈ annulus K (2*(2*L)) X,
          f n * piece I ψ F (idx z) n‖ := by
  obtain ⟨A,hA,h⟩ := spaced_weight e hc (N*enlargement B)
  refine ⟨A,hA,?_⟩
  intro ι inst x I L X H k S ψ F f hH W hi hgeom hf
  obtain ⟨hz,hI,hI'⟩ := piece_inside W hB hH hi hgeom
  let w (i) := ‖∑ n ∈ annulus K (2*(2*L)) X, f n * piece I ψ F i n‖
  obtain ⟨U,hw,hs⟩ := h hH W w
  have hpos := Nat.mul_pos (Nat.mul_pos hN (enlargement_pos B)) hH
  obtain ⟨Z,u,hu,he,hsep,hsum⟩ := reindex_selection w (centredOffset e (B*H)) hpos hs
  rw [Nat.mul_assoc] at hsep
  refine ⟨Z,?_,u,hu,he,hsep,?_,?_⟩
  · intro z h
    rw [show z = x (u ⟨z,h⟩) + centredOffset e (B*H) from he ⟨z,h⟩]
    exact hz _
  · intro z
    rw [he z]
    exact piece_cut W hB hH _ (hf _)
  · rw [piece_total _ _ _ _ _ _ hI hI']
    exact hw.trans_eq (congrArg (fun t => (A:ℝ) * t) hsum)

end SarnakK.PrimeTransfer.MarkGraph
