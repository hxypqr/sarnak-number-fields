module

public import SarnakK.RaisingBridgeTableSample

/-!
# Windows for independent block dictionaries

The total harmonic weight is bounded by the frozen scale times one
plus the relative variation, uniformly over the local dictionary.
This supplies an atom window from the local unit bound alone.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K] {X V : Type} [Fintype V]
    {p : X → ℝ} {s δ : ℝ} (G : HarmonicGrid K V p s δ)

variable [Fintype X] [Nonempty V] {U : Set (V → ℂ)} {M : ℝ}

theorem HarmonicGrid.window (hp : ∀ x, 0 < p x) (h1 : ∑ x, p x = 1)
    (hM : (1+δ) * s ≤ M^2) (hu : ∀ b ∈ U, ∀ v, ‖b v‖ ≤ 1) :
    Nonempty (AtomWindow (G.atoms (fun _ => U)) M) := by
  let S := Finset.univ.image (fun i : X × V => G.site i.1 i.2)
  have hs (x : X) (v : V) : G.site x v ∈ S :=
    Finset.mem_image.mpr ⟨(x,v),Finset.mem_univ _,rfl⟩
  refine atomWindow_of_cover S ?_ ?_ (G.atom_unit hu)
  · intro a ha n hn
    obtain ⟨b,_,rfl⟩ := ha
    exact G.write_supported hs b n hn
  let f : X → V → ℂ := fun _ _ => 1
  have he := G.energy hp h1 hs (G.write_covered f) (t := 1)
    (fun x => by rw [G.read_write]; simp [f])
  rw [mul_one] at he
  refine le_trans (le_of_eq ?_) (he.trans hM)
  unfold harmonicMoment
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨⟨x,v⟩,_,rfl⟩ := Finset.mem_image.mp hn
  have h : G.write f (G.site x v) = 1 := congrFun (congrFun (G.read_write f) x) v
  dsimp only
  rw [h]

end SarnakK.PrimeTransfer
