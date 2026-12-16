module

public import SarnakK.SignBridgeReal
public import SarnakK.RaisingBridgeCutStart
public import SarnakK.RaisingBridgeCutRows

/-!
# Regrouping the initial half-space cuts
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter Topology MeasureTheory Hecke PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {A : BallSupply K}

open WeightedDescent.Harmonic
variable {k r h : ℕ}


omit [NumberField K] in
theorem cutWord_nested {f : 𝓞 K → ℂ} :
    CutWord (clipped S r) k f ↔ CutWord S (r+k) f := by
  constructor
  · rintro ⟨g,hg,q,hq⟩
    have h : CutWord S r g := hg
    exact (funext hq).symm ▸ h.clip q
  rintro ⟨g,hg,q,hq⟩
  let u (x : 𝓞 K) := if ∀ i : Fin r, cutAt (q (Fin.castAdd k i)) x then g x else 0
  refine ⟨u,⟨g,hg,fun i => q (Fin.castAdd k i),fun _ => rfl⟩,
    fun i => q (Fin.natAdd r i),?_⟩
  intro x
  simp only [hq,Fin.forall_fin_add (fun i => cutAt (q i) x),u]
  split_ifs <;> grind

theorem cutWords_nested :
    cutWords e (clipped S r) k h = cutWords e S (r+k) h := by
  ext w
  simp only [cutWords,Set.mem_ofPred_eq,cutWord_nested]

omit [NumberField K] in
theorem clipped_affine (ha : AffineStable S) : AffineStable (clipped S r) :=
  fun p a _ hf => CutWord.precompose hf ha p a

omit [NumberField K] in
theorem clipped_phase (hp : PhaseStable S) : PhaseStable (clipped S r) :=
  fun _ hc _ hf => CutWord.phase hf hp hc

theorem piece_clipped (e : Coordinates K) (ha : AffineStable S)
    (hp : PhaseStable S) (r : ℕ) (H h : ℕ) :
    pieceWords e (clipped S r) H h ⊆ cutWords e (clipped S r) (2*dK) h := by
  rw [cutWords_nested]
  exact pieceWords_cut e ha hp r H h

end SarnakK.PrimeTransfer
