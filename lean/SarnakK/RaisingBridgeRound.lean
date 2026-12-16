module

public import SarnakK.RaisingBridgeDictionary
public import SarnakK.RaisingBridgePatch

/-!
# Simultaneous rounding of the lower grid

For the dictionary of arbitrarily patched block atoms, every
cost-bounded test admits one code per block from the same finite
alphabet. Both cost and support are preserved. The sup norm estimate
also holds on the complement of the grid.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K] {X V : Type} [Fintype V]
    {p : X → ℝ} {s δ : ℝ} (G : HarmonicGrid K V p s δ)

variable {U : Set (V → ℂ)} {H : ℝ}

def HarmonicGrid.readLinear (x : X) : (𝓞 K → ℂ) →ₗ[ℝ] (V → ℂ) where
  toFun := fun a => G.read a x
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem HarmonicGrid.read_cost {a : 𝓞 K → ℂ}
    (ha : WaveCost (G.atoms (fun _ => U)) H a) (x : X) :
    WaveCost U H (G.read a x) := by
  have h (b : 𝓞 K → ℂ) (hb : b ∈ G.atoms (fun _ => U)) :
      WaveCost U 1 (G.readLinear x b) := by
    obtain ⟨f,hf,rfl⟩ := hb
    change WaveCost U 1 (G.read (G.write f) x)
    rw [G.read_write]
    exact (hf x).cost
  have hc := ha.map (G.readLinear x) zero_le_one h
  rw [one_mul] at hc
  exact hc

theorem HarmonicGrid.covers_atoms {a : 𝓞 K → ℂ}
    (ha : WaveCost (G.atoms (fun _ => U)) H a) : G.covers a := by
  intro n hn
  by_contra h
  apply hn
  refine ha.vanishes fun b hb => ?_
  obtain ⟨f,hf,rfl⟩ := hb
  exact Classical.byContradiction fun hz => h (G.write_covered f n hz)

theorem HarmonicGrid.atom_unit (h : ∀ f ∈ U, ∀ v, ‖f v‖ ≤ 1)
    (a : 𝓞 K → ℂ) (ha : a ∈ G.atoms (fun _ => U)) (n : 𝓞 K) :
    ‖a n‖ ≤ 1 := by
  obtain ⟨f,hf,rfl⟩ := ha
  exact G.write_bound f zero_le_one (fun x => (hf x).unit_bound h) n

theorem HarmonicGrid.round [Fintype X] [Nonempty V] {T : Type} {ρ η : ℝ} {m : ℕ}
    (N : SignedCover U T ρ) (hu : ∀ f ∈ U, ∀ v, ‖f v‖ ≤ 1)
    (hm : 0 < m) (he : 0 < η) (he' : η ≤ 4)
    (hs : 32 * Real.log (4 * Fintype.card V) ≤ (m : ℝ) * η^2)
    (hH : 0 < H) (hρ : 0 ≤ ρ) {a : 𝓞 K → ℂ}
    (ha : WaveCost (G.atoms (fun _ => U)) H a) :
    ∃ b : X → Fin m → T,
      let D := G.write (fun x => N.decode H (b x))
      WaveCost (G.atoms (fun _ => U)) H D ∧ ∀ n, ‖D n - a n‖ ≤ H * (ρ + 2*η) := by
  choose b hb using fun x => N.round hu hm he he' hs hH (G.read_cost ha x)
  refine ⟨b,G.patch (U := fun _ => U) (Set.Subset.rfl) hH _
    (fun x => N.decode_cost hH.le hm (b x)),?_⟩
  let f := fun x => N.decode H (b x)
  intro n
  by_cases h : ∃ x v, G.site x v = n
  · obtain ⟨x,v,rfl⟩ := h
    change ‖G.read (G.write f) x v - G.read a x v‖ ≤ _
    rw [G.read_write]
    exact hb x v
  have hz : a n = 0 := Classical.byContradiction fun hn => h (G.covers_atoms ha n hn)
  have hz' : G.write f n = 0 := Classical.byContradiction fun hn => h (G.write_covered f n hn)
  change ‖G.write f n - a n‖ ≤ _
  rw [hz,hz',sub_zero,norm_zero]
  positivity

end SarnakK.PrimeTransfer
