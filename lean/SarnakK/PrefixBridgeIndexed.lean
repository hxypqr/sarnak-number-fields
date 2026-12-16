module

public import SarnakK.PrefixBridgeGeometry
public import SarnakK.PrefixBridgeChosen

/-!
# Assigning the two slices to their histories

Each lower tuple and each pair of lower and upper tuples names a
history state uniquely. Passing through these equivalences preserves
the actual window, including its timed measure and its sites.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter NumberField MeasureTheory Hecke CellLaw PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {P : BallSupply K}
    {A : EntropyState e R U} {H G : EntropyHistory e R U}
    {B : Type} [Fintype B] {r : B → Ideal (𝓞 K)}
    (L : UpperBox e Ω R U P)
    (C : EntropyLayout (EntropyHistory.start A) H) (D : EntropyLayout H G)
    {F : PrefixFrame C.slots.ideals r}
    {c T r₀ W : ℝ}

local notation "dK" => Module.finrank ℚ K

variable (Z : PrefixDesign e C.slots F T (prefixSites (Module.finrank ℚ K) c (prefixOuter e) W))
    (V : PrefixSizing e L.B c T r₀ W (prefixFactor e))

include V in
set_option maxHeartbeats 1500000 in
theorem PrefixDesign.lower_slices (hR : Tendsto R (U : Filter ℕ) atTop)
    (hw : ∀ j, Nonempty (PrefixWindow e (H.state (C.baseIndex j)).toEntropyWindow
      c T r₀ W (C.slots.spanSize j))) :
    ∃ lo : ∀ i, EntropySlice (H.state i) (prefixSliceLoss e L.B c r₀),
      ∀ j, (lo (C.baseIndex j)).inner = L.prefixWindow hR
        (Nat.mul_pos (prefixPadding_pos e) (Z.pos j))
        (prefix_centre_nonempty e ((prefixPadding e : ℝ)*Z.q j)) := by
  have hk (j) : (Z.k j : ℝ)^dK ∈ Set.Icc (3/4*T^dK*C.slots.spanSize j)
      (prefixFactor e*(3/4*T^dK*C.slots.spanSize j)) := by
    rw [← Z.scale j]
    exact Z.time j
  choose f hf using fun j => PrefixSizing.lower_slice L V hR (Classical.choice (hw j))
    (C.slots.spanSize_pos j) (Z.pos j) (hk j) (Z.lower j)
  obtain ⟨lo,hlo⟩ := (Equiv.piCongrLeft' (fun i => EntropySlice (H.state i) (prefixSliceLoss e L.B c r₀))
    C.baseIndex.symm).surjective f
  refine ⟨lo,fun j => ?_⟩
  have he : lo (C.baseIndex j) = f j := congrFun hlo j
  rw [he]
  exact hf j

include V in
set_option maxHeartbeats 2000000 in
theorem PrefixDesign.upper_slices (hR : Tendsto R (U : Filter ℕ) atTop)
    (N : D.slots.Tuple → ℕ) (hN : ∀ b, 0 < N b)
    (hz : ∀ b, (N b : ℝ)^dK ≤ D.slots.spanSize b ∧
      D.slots.spanSize b ≤ 4/3 * (N b : ℝ)^dK)
    (hw : ∀ j b, Nonempty (PrefixWindow e
      (G.state (D.suffix.join (C.baseIndex j,D.index b))).toEntropyWindow
      c T r₀ W (C.slots.spanSize j * D.slots.spanSize b))) :
    ∃ up : ∀ i, EntropySlice (G.state i) (prefixSliceLoss e L.B c r₀), ∀ j b,
      (up (D.suffix.join (C.baseIndex j,D.index b))).inner = L.prefixWindow hR
        (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 3) (hN b)) (Z.pos j))
        (s := cube e (2^(Z.side j (N b)))) (by rw [← Finset.card_pos,card_cube]; positivity) := by
  let E := (Equiv.prodCongr C.baseIndex D.index).trans D.suffix.join
  have hk (j) : (Z.k j : ℝ)^dK ∈ Set.Icc (3/4*T^dK*C.slots.spanSize j)
      (prefixFactor e*(3/4*T^dK*C.slots.spanSize j)) := by
    rw [← Z.scale j]
    exact Z.time j
  choose f hf using fun i : C.slots.Tuple × D.slots.Tuple =>
    PrefixSizing.upper_slice L V hR (n := Z.side i.1 (N i.2)) (Classical.choice (hw i.1 i.2))
      (C.slots.spanSize_pos i.1) (Z.pos i.1) (hN i.2) (hz i.2)
      (hk i.1) (Z.upper i.1 (N i.2) (hN i.2))
  obtain ⟨up,hup⟩ := (Equiv.piCongrLeft' (fun i => EntropySlice (G.state i) (prefixSliceLoss e L.B c r₀))
    E.symm).surjective f
  refine ⟨up,fun j b => ?_⟩
  have he : up (D.suffix.join (C.baseIndex j,D.index b)) = f (j,b) := congrFun hup (j,b)
  rw [he]
  exact hf (j,b)

end SarnakK.OrdinaryLaw
