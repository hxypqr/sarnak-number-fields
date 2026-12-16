module

public import SarnakK.HeckeBridgeWords

/-!
# A block dictionary independent of the choice of grid bounds

The support and the words on each block specify the same dictionary
for every valid set of scale and variation bounds. This description
can index the layers of an iteration without indexing grid proofs.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


def meshWords (e : Coordinates K) (L Y : ℝ) (h : ℕ)
    (U : Set (↥(cube e h) → ℂ)) : Set (𝓞 K → ℂ) :=
  {F | (∀ n, F n ≠ 0 → ∃ y : GridSet K L Y, ∃ v : ↥(cube e h),
        (h : 𝓞 K)*y.val + v.val = n) ∧
    ∀ y : 𝓞 K, SignedAtom U (fun v : ↥(cube e h) => F ((h : 𝓞 K)*y + v.val))}

def HasSignedCover {V : Type} (U : Set (V → ℂ)) (h k : ℕ) (ρ : ℝ) : Prop :=
  ∃ (T : Type) (_ : Fintype T), Fintype.card T ≤ h^k ∧ Nonempty (SignedCover U T ρ)

variable {e : Coordinates K} {h : ℕ} {L L' Y C δ : ℝ}
    {U U' : Set (↥(cube e h) → ℂ)}

theorem AnnulusGrid.words_eq (G : AnnulusGrid e L Y h C δ) :
    G.words U = meshWords e L Y h U := by
  ext F
  constructor
  · intro hF
    exact ⟨G.toGrid.covers_atoms (WaveCost.atom hF),G.words_read hF⟩
  rintro ⟨hs,hw⟩
  exact ⟨G.toGrid.read F,fun j => hw j.val,G.toGrid.write_read hs⟩

theorem meshWords_mono (hL : 0 < L) (hl : L ≤ L') (hY : 0 ≤ Y) (hu : U ⊆ U') :
    meshWords e L Y h U ⊆ meshWords e L' Y h U' := by
  rintro F ⟨hs,hw⟩
  refine ⟨?_,fun y => (hw y).imp_right (Or.imp (fun h => hu h) (fun h => hu h))⟩
  intro n hn
  obtain ⟨j,v,rfl⟩ := hs n hn
  have hj : annulus K (2*L) Y ⊆ annulus K (2*L') Y :=
    annulus_widen (by positivity) (by linarith) hY
  exact ⟨⟨j.val,hj j.property⟩,v,rfl⟩

theorem meshWords_neg : ∀ F ∈ meshWords e L Y h U, -F ∈ meshWords e L Y h U := by
  rintro F ⟨hs,hw⟩
  exact ⟨fun n hn => hs n (fun he => hn (by simp [he])),fun y => (hw y).neg⟩

theorem HasSignedCover.weaken {V : Type} {U : Set (V → ℂ)} {h k : ℕ} {ρ η : ℝ}
    (hc : HasSignedCover U h k ρ) (hle : ρ ≤ η) : HasSignedCover U h k η := by
  obtain ⟨T,hT,ht,⟨net⟩⟩ := hc
  refine ⟨T,hT,ht,⟨⟨net.word,net.cost,?_⟩⟩⟩
  intro a ha
  obtain ⟨i,hi⟩ := net.cover a ha
  exact ⟨i,fun v => (hi v).trans hle⟩

end SarnakK.PrimeTransfer
